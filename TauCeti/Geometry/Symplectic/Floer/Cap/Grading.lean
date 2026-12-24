/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index of raw caps and cap classes

Let $`\gamma` be a loop based at $`x` in a Hausdorff σ-compact manifold $`M` with a fiberwise
nondegenerate two-form $`\sigma`, such as a contractible one-periodic orbit of a Hamiltonian on a
closed symplectic manifold, and let $`\Phi(t) : T_{\gamma 0} M \simeq T_{\gamma t} M` be a
continuous family of linear maps preserving $`\sigma`, such as the linearized flow along the orbit.
For a smooth based cap $`u` of $`\gamma`, the Conley–Zehnder index of $`\Phi` along the capped loop
$`(\gamma, u)` is {name}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex`. This file shows that it
is a function of the raw cap of $`u` ({forward_lean}`TauCeti.Floer.RawCap γ`, a homotopy class
of discs bounding $`\gamma`), extends it to all raw caps of $`\gamma`, and descends it to the cap
classes {forward_lean}`TauCeti.Floer.SphericalCapClass ω c γ` of capped Hamiltonian Floer theory.
At a nondegenerate orbit the index is an integer, the grading of the capped orbit.

* *Raw caps.* Once $`\gamma` has one smooth based cap, the index extends to all raw caps of
  $`\gamma` ({forward}`TauCeti.Floer.RawCap.conleyZehnderIndex`). On the raw cap of every smooth
  based cap $`u` it is the index along $`(\gamma, u)`
  ({forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_homotopyClass`), and gluing a sphere
  $`a \in \pi_2(M, x)` to a raw cap lowers it by twice the first Chern number of $`a`
  ({forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_vadd`).
* *Cap classes.* Let $`\omega` and $`c` be homomorphisms on $`H_2(M; \mathbb{Z})` defining the
  period group $`\Gamma =` {name}`TauCeti.Floer.SphericalPeriodGroup` of $`\omega` and $`c`, with
  $`c` the first Chern number on spherical classes: $`c` of the Hurewicz class of every sphere $`a`
  is $`c_1(a)`. Such a $`c` exists
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_addMonoidHom_hurewiczIntHom_eq_firstChernHom`).
  Then the index descends to the cap classes of $`\gamma`
  ({forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`), and recapping a cap class by
  $`B \in \Gamma` lowers it by the degree $`2 c_1(B)` of $`B`
  ({forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_vadd`). Two cap classes have the
  same index exactly when the class by which they differ has first Chern number zero
  ({forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_eq_conleyZehnderIndex_iff`), so a
  cap class is determined by its capped action and its Conley–Zehnder index
  ({forward}`TauCeti.Floer.SphericalCapClass.eq_iff_action_eq_and_conleyZehnderIndex_eq`): the two
  invariants of a capped orbit separate the cap classes, as the joint kernel defining $`\Gamma`
  requires.
* *Reflection.* If $`\Phi` starts at the identity and $`\Phi'` is a family along the reversed loop
  $`\bar{\gamma}` with $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`, such as the linearized flow of the
  reflected Hamiltonian $`H^\vee_t = -H_{-t}` along the reflected orbit, then the index of $`\Phi'`
  at the reflected raw cap or cap class ({name}`TauCeti.Floer.RawCap.reflect`,
  {name}`TauCeti.Floer.SphericalCapClass.reflect`) is minus the index of $`\Phi`
  ({forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`), from the identity for
  smooth caps {name}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_comp_prodMap_neg`:
  $`\operatorname{CZ}(H^\vee, \text{reflected cap}) = -\operatorname{CZ}(H, \text{cap})`. The same
  holds for a family $`\Phi'` along a loop with the values of $`\bar{\gamma}` based at a point equal
  to $`x`, such as the loop of the reflected orbit, with the reflected cap class read as a cap class
  of that loop ({forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_congrLoop_reflect`).
* *Integrality.* Suppose that $`\Phi` starts at the identity and that its endpoint $`\Phi(1)` fixes
  no nonzero vector, as the linearized flow along a nondegenerate one-periodic orbit does. In a
  periodic symplectic frame along $`\gamma`, $`\Phi` becomes a path of linear symplectic maps from
  the identity to a map without the eigenvalue $`1`, whose index is an integer
  ({name (scope := "TauCeti.Geometry.Symplectic.ConleyZehnder.Parity")}`TauCeti.SymplecticForm.exists_int_conleyZehnderIndex_eq_of_one`).
  Hence the index of every smooth cap, raw cap and cap class of $`\gamma` is an integer
  ({name}`TauCeti.SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq`,
  {name}`TauCeti.Floer.IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq`,
  {forward}`TauCeti.Floer.RawCap.exists_int_conleyZehnderIndex_eq`,
  {forward}`TauCeti.Floer.SphericalCapClass.exists_int_conleyZehnderIndex_eq`). If the end value of
  $`\Phi` is an endomorphism $`P` of $`T_{\gamma 0} M`, the index is an integer $`k` with
  $`(-1)^{n - k} = \operatorname{sign} \det(1 - P)`, where $`2 n` is the dimension of $`M`
  ({name}`TauCeti.SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq`,
  {name}`TauCeti.Floer.IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`,
  {forward}`TauCeti.Floer.RawCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`,
  {forward}`TauCeti.Floer.SphericalCapClass.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`),
  since recapping changes the index by an even integer.
* *The grading.* The grading of a cap class {forward}`TauCeti.Floer.SphericalCapClass.grading` is
  the nearest integer to its index, which is the index itself at a nondegenerate orbit
  ({forward}`TauCeti.Floer.SphericalCapClass.grading_eq`). Recapping by $`B \in \Gamma` lowers it by
  $`2 c_1(B)` ({forward}`TauCeti.Floer.SphericalCapClass.grading_vadd`) for every $`\Phi`, and a cap
  class is determined by its capped action and its grading
  ({forward}`TauCeti.Floer.SphericalCapClass.eq_iff_action_eq_and_grading_eq`). The parity of
  $`n + \mu` is that of $`\operatorname{sign} \det(1 - P)` for all cap classes
  ({forward}`TauCeti.Floer.SphericalCapClass.negOnePow_add_grading`). At a nondegenerate orbit
  reflection negates the grading ({forward}`TauCeti.Floer.SphericalCapClass.grading_reflect`).

## Sign convention

Recapping by $`B` lowers both the Conley–Zehnder index, by $`2 c_1(B)`, and the capped action, by
the area of $`B` ({name}`TauCeti.Floer.SphericalCapClass.action_vadd`), so the index moves with the
action, as the grading of capped Hamiltonian Floer theory does. In the sign convention of
{name}`TauCeti.SymplecticForm.conleyZehnderIndex`, which reads paths in bases in which the
symplectic form has the matrix {name}`Matrix.J`, the index is therefore the grading $`\mu` itself,
not its negative. This agrees with the normalization of $`\mu` at the constant orbits of a small
Morse Hamiltonian $`\varepsilon F`, whose index is $`\operatorname{ind}_p(F) - n`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub) (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.ConleyZehnder.Manifold")}`exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). The convention
$`\mu = -\operatorname{CZ}` refers to the index read in complex coordinates, which has the opposite
sign.

## Main definitions

* {forward}`TauCeti.Floer.RawCap.conleyZehnderIndex`: the Conley–Zehnder index of a raw cap.
* {forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`: the Conley–Zehnder index of a cap
  class.
* {forward}`TauCeti.Floer.SphericalCapClass.grading`: the grading of a cap class.

## Main results

* {forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_homotopyClass`: on the raw cap of a smooth based
  cap it is the index of the smooth cap.
* {forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_vadd`,
  {forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_vadd`: the recapping laws.
* {forward}`TauCeti.Floer.SphericalCapClass.eq_iff_action_eq_and_conleyZehnderIndex_eq`: a cap class
  is determined by its action and its Conley–Zehnder index.
* {forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_congrLoop_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.grading_reflect`: the reflection identity
  $`\operatorname{CZ}(H^\vee, \text{reflected cap}) = -\operatorname{CZ}(H, \text{cap})`.
* {forward}`TauCeti.Floer.RawCap.exists_int_conleyZehnderIndex_eq`,
  {forward}`TauCeti.Floer.SphericalCapClass.exists_int_conleyZehnderIndex_eq`: integrality at a
  nondegenerate orbit.
* {forward}`TauCeti.Floer.RawCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`,
  {forward}`TauCeti.Floer.SphericalCapClass.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`,
  {forward}`TauCeti.Floer.SphericalCapClass.negOnePow_add_grading`: the parity of the index and of
  the grading.
* {forward}`TauCeti.Floer.SphericalCapClass.grading_eq`,
  {forward}`TauCeti.Floer.SphericalCapClass.grading_vadd`,
  {forward}`TauCeti.Floer.SphericalCapClass.eq_iff_action_eq_and_grading_eq`: the grading is the
  index at a nondegenerate orbit, its recapping law, and the separation of cap classes.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a capped periodic orbit and
  its change under recapping).
* D. Salamon, _Lectures on Floer homology_, Section 2.4 (the parity of the Conley–Zehnder index).
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524 (the grading of capped orbits).
-/

public section

noncomputable section

open Set CategoryTheory HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### The Conley–Zehnder index of a raw cap -/

namespace RawCap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M} {x : M} {γ : Ω M x}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}

/-- The *Conley–Zehnder index of a raw cap* {lean}`D` of a loop {lean}`γ` with a smooth based cap
$`u_0`, for a fiberwise nondegenerate two-form {lean}`σ` and a continuous family {lean}`Φ` of linear
maps along {lean}`γ` preserving {lean}`σ`: the index of {lean}`Φ` along the capped loop
$`(\gamma, u_0)` minus twice the first Chern number of the sphere $`D \mathbin{-_v} [u_0]` by which
{lean}`D` differs from the raw cap of $`u_0`. It is defined only for loops that have a smooth based
cap. On the raw cap of every smooth based cap $`u` it is the index along $`(\gamma, u)`
({forward}`TauCeti.Floer.RawCap.conleyZehnderIndex_homotopyClass`), so it does not depend on $`u_0`.
-/
def conleyZehnderIndex (h : σ.IsNondegenerate) (hcap : ∃ u, IsSmoothBasedCap I γ u)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (D : RawCap γ) : ℝ :=
  hcap.choose_spec.conleyZehnderIndex h hΦ hΦσ -
    2 * (h.firstChernHom x (D -ᵥ hcap.choose_spec.homotopyClass) : ℝ)

variable (h : σ.IsNondegenerate) (hcap : ∃ u, IsSmoothBasedCap I γ u)
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
    (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)

/-- The defining equation of {name}`TauCeti.Floer.RawCap.conleyZehnderIndex`. -/
theorem conleyZehnderIndex_def (D : RawCap γ) :
    conleyZehnderIndex h hcap hΦ hΦσ D = hcap.choose_spec.conleyZehnderIndex h hΦ hΦσ -
      2 * (h.firstChernHom x (D -ᵥ hcap.choose_spec.homotopyClass) : ℝ) :=
  (rfl)

/-- *The index of a smooth cap.* The Conley–Zehnder index of the raw cap of a smooth based cap
{lean}`u` of {lean}`γ` is the Conley–Zehnder index of {lean}`Φ` along the capped loop
$`(\gamma, u)`. -/
theorem conleyZehnderIndex_homotopyClass {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I γ u) :
    conleyZehnderIndex h hcap hΦ hΦσ hu.homotopyClass = hu.conleyZehnderIndex h hΦ hΦσ := by
  rw [conleyZehnderIndex_def,
    hcap.choose_spec.conleyZehnderIndex_eq_sub_two_mul_firstChernHom h hu hΦ hΦσ]

/-- *The recapping law.* Gluing a sphere $`a \in \pi_2(M, x)` to a raw cap, with the orientation of
the cap, lowers its Conley–Zehnder index by twice the first Chern number of {lean}`a`. -/
theorem conleyZehnderIndex_vadd (a : Additive (π_ 2 M x)) (D : RawCap γ) :
    conleyZehnderIndex h hcap hΦ hΦσ (a +ᵥ D) =
      -2 * (h.firstChernHom x a : ℝ) + conleyZehnderIndex h hcap hΦ hΦσ D := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def, vadd_vsub_assoc, map_add, Int.cast_add]
  ring

/-- *Two raw caps differ by a sphere.* The Conley–Zehnder indices of two raw caps of {lean}`γ`
differ by minus twice the first Chern number of the sphere by which they differ. -/
theorem conleyZehnderIndex_sub_conleyZehnderIndex (D' D : RawCap γ) :
    conleyZehnderIndex h hcap hΦ hΦσ D' - conleyZehnderIndex h hcap hΦ hΦσ D =
      -2 * (h.firstChernHom x (D' -ᵥ D) : ℝ) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  conv_lhs => rw [← vsub_vadd D' D, conleyZehnderIndex_vadd]
  ring

/-- *The index of a raw cap of a nondegenerate orbit is an integer.* If the family {lean}`Φ` starts
at the identity and its endpoint $`\Phi(1)` fixes no nonzero vector, as the linearized flow along a
nondegenerate periodic orbit does, the Conley–Zehnder index of every raw cap of {lean}`γ` is an
integer. -/
theorem exists_int_conleyZehnderIndex_eq (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0)
    (D : RawCap γ) : ∃ k : ℤ, conleyZehnderIndex h hcap hΦ hΦσ D = k := by
  obtain ⟨k, hk⟩ := hcap.choose_spec.exists_int_conleyZehnderIndex_eq h hΦ hΦσ hΦ₀ hΦ₁
  refine ⟨k - 2 * h.firstChernHom x (D -ᵥ hcap.choose_spec.homotopyClass), ?_⟩
  rw [conleyZehnderIndex_def, hk]
  push_cast
  ring

/-- *The parity of the index of a raw cap.* If {lean}`Φ` starts at the identity and its end value is
an endomorphism {lean}`P` of $`T_{\gamma 0} M` without the eigenvalue $`1`, as for the linearized
flow along a nondegenerate periodic orbit, then the Conley–Zehnder index of every raw cap of
{lean}`γ` is an integer $`k` with $`(-1)^{n - k} = \operatorname{sign} \det(1 - P)`, where $`2 n` is
the dimension of {lean}`M`. -/
theorem exists_int_conleyZehnderIndex_eq_and_negOnePow_eq (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)} (hP : ∀ v, Φ 1 v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) (D : RawCap γ) :
    ∃ k : ℤ, conleyZehnderIndex h hcap hΦ hΦσ D = k ∧
      ((((Module.finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) := by
  obtain ⟨k, hk, hpar⟩ :=
    hcap.choose_spec.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq h hΦ hΦσ hΦ₀ hP hPdet
  -- The index of `D` differs from that of the chosen smooth cap by an even integer.
  set a := h.firstChernHom x (D -ᵥ hcap.choose_spec.homotopyClass)
  refine ⟨k - 2 * a, ?_, ?_⟩
  · rw [conleyZehnderIndex_def, hk]
    push_cast
    ring
  · rw [← hpar, show ((Module.finrank ℝ E / 2 : ℕ) : ℤ) - (k - 2 * a) =
      ((Module.finrank ℝ E / 2 : ℕ) : ℤ) - k + 2 * a by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]

/-- *The reflection identity for raw caps.* Let {lean}`Φ` start at the identity, and let {lean}`Φ'`
be a family along the reversed loop {lean}`γ.symm` with $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`,
such as the linearized flow of the reflected Hamiltonian $`H^\vee_t = -H_{-t}` along the reflected
orbit when {lean}`Φ` is that of {lean}`H`. Then the Conley–Zehnder index of {lean}`Φ'` at the
reflected raw cap {lean}`RawCap.reflect D` is minus the index of {lean}`Φ` at {lean}`D`:
$`\operatorname{CZ}(H^\vee, \text{reflected cap}) = -\operatorname{CZ}(H, \text{cap})`. -/
theorem conleyZehnderIndex_reflect (hcap' : ∃ u, IsSmoothBasedCap I γ.symm u)
    (hΦ₀ : ∀ v, Φ 0 v = v)
    {Φ' : ∀ t, TangentSpace I (γ.symm 0) ≃L[ℝ] TangentSpace I (γ.symm t)}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ.symm 0) ↦
      (⟨γ.symm q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ.symm t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ.symm 0) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (D : RawCap γ) :
    conleyZehnderIndex h hcap' hΦ' hΦ'σ (reflect D) = -conleyZehnderIndex h hcap hΦ hΦσ D := by
  obtain ⟨u, hu⟩ := id hcap
  have : Nonempty (RawCap γ) := ⟨D⟩
  -- Reduce to the raw cap of `u`, whose reflection is the raw cap of the reflected cap.
  rw [← vsub_vadd D hu.homotopyClass, reflect_vadd, conleyZehnderIndex_vadd,
    conleyZehnderIndex_vadd, ← hu.homotopyClass_comp_prodMap_neg,
    conleyZehnderIndex_homotopyClass, conleyZehnderIndex_homotopyClass,
    hu.conleyZehnderIndex_comp_prodMap_neg h hΦ hΦσ hΦ₀ hΦ' hΦ'σ hΦ'Φ, map_neg, Int.cast_neg]
  ring

end RawCap

/-! ### The Conley–Zehnder index of a cap class -/

namespace SphericalCapClass

open AlgebraicTopology

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M} {x : M} {γ : Ω M x}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- The *Conley–Zehnder index of a cap class*, for a fiberwise nondegenerate two-form {lean}`σ`, a
continuous family {lean}`Φ` of linear maps along {lean}`γ` preserving {lean}`σ`, and a homomorphism
{lean}`c` on $`H_2(M; \mathbb{Z})` that is the first Chern number of {lean}`σ` on the Hurewicz
classes of spheres ({lean}`hc`): the Conley–Zehnder index
{name}`TauCeti.Floer.RawCap.conleyZehnderIndex` of any raw cap in the class. It is well defined
because raw caps in the same class differ by a sphere whose Hurewicz class has zero {lean}`c`, hence
zero first Chern number. -/
def conleyZehnderIndex (h : σ.IsNondegenerate)
    (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hcap : ∃ u, IsSmoothBasedCap I γ u)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    SphericalCapClass ω c γ → ℝ :=
  lift (-(Int.castAddHom ℝ).comp (PeriodGroup.degree _ _))
    (RawCap.conleyZehnderIndex h hcap hΦ hΦσ) fun a D ↦ by
      simp [RawCap.conleyZehnderIndex_vadd, PeriodGroup.degree_apply,
        SphericalPeriodGroup.chern_ofHomotopyGroup, hc]

variable (h : σ.IsNondegenerate) (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
  (hcap : ∃ u, IsSmoothBasedCap I γ u)
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
    (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)

/-- The Conley–Zehnder index of the cap class of a raw cap is the index of the raw cap. -/
@[simp]
theorem conleyZehnderIndex_mk (D : RawCap γ) :
    conleyZehnderIndex h hc hcap hΦ hΦσ (mk ω c D) = RawCap.conleyZehnderIndex h hcap hΦ hΦσ D :=
  lift_mk _ _ _ D

/-- *The index of the cap class of a smooth cap in any frame.* The Conley–Zehnder index of the cap
class of a smooth based cap {lean}`u` of {lean}`γ` is the Conley–Zehnder index of {lean}`Φ` read in
any symplectic frame along {lean}`u`, with any symplectic model $`(W, \omega_0)`, that is constant
on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the unit square, restricted to {lean}`γ`. -/
theorem conleyZehnderIndex_mk_homotopyClass_eq_frameConleyZehnderIndex {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I γ u) {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ ω₀ u χ)
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) :
    conleyZehnderIndex h hc hcap hΦ hΦσ (mk ω c hu.homotopyClass) =
      frameConleyZehnderIndex ω₀ (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ) hΦ
        hΦσ := by
  rw [conleyZehnderIndex_mk, RawCap.conleyZehnderIndex_homotopyClass,
    hu.conleyZehnderIndex_eq h hχ hχ₀]

/-- *The reflection identity for cap classes.* For {lean}`Φ` starting at the identity and a family
{lean}`Φ'` along the reversed loop with $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`, the Conley–Zehnder
index of {lean}`Φ'` at the reflected cap class of {lean}`γ.symm` is minus the index of {lean}`Φ` at
the cap class. -/
theorem conleyZehnderIndex_reflect (hcap' : ∃ u, IsSmoothBasedCap I γ.symm u)
    (hΦ₀ : ∀ v, Φ 0 v = v)
    {Φ' : ∀ t, TangentSpace I (γ.symm 0) ≃L[ℝ] TangentSpace I (γ.symm t)}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ.symm 0) ↦
      (⟨γ.symm q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ.symm t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ.symm 0) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (q : SphericalCapClass ω c γ) :
    conleyZehnderIndex h hc hcap' hΦ' hΦ'σ (reflect q) =
      -conleyZehnderIndex h hc hcap hΦ hΦσ q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, conleyZehnderIndex_mk, conleyZehnderIndex_mk,
      RawCap.conleyZehnderIndex_reflect h hcap hΦ hΦσ hcap' hΦ₀ hΦ' hΦ'σ hΦ'Φ]

/-- *The reflection identity for cap classes, on a loop equal to the reversed loop.* Let {lean}`γ'`
be a loop based at a point {lean}`x'` equal to {lean}`x`, with the values of the reversed loop
{lean}`γ.symm`, such as the loop of the reflected orbit, and let {lean}`Φ'` be a family along
{lean}`γ'` with $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`. Then the Conley–Zehnder index of {lean}`Φ'`
at the reflected cap class, read as a cap class of {lean}`γ'`
({name}`TauCeti.Floer.SphericalCapClass.congrLoop`), is minus the index of {lean}`Φ` at the cap
class. -/
theorem conleyZehnderIndex_congrLoop_reflect {x' : M} (hx : x = x') {γ' : Ω M x'}
    (hγ : ∀ t, γ.symm t = γ' t)
    (hc' : ∀ a, c (hurewiczIntHom M x' 1 a) = h.firstChernHom x' a)
    (hcap' : ∃ u, IsSmoothBasedCap I γ' u) (hΦ₀ : ∀ v, Φ 0 v = v)
    {Φ' : ∀ t, TangentSpace I (γ' 0) ≃L[ℝ] TangentSpace I (γ' t)}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ' t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ' 0) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (q : SphericalCapClass ω c γ) :
    conleyZehnderIndex h hc' hcap' hΦ' hΦ'σ (congrLoop hx hγ (reflect q)) =
      -conleyZehnderIndex h hc hcap hΦ hΦσ q := by
  subst hx
  obtain rfl : γ.symm = γ' := Path.ext (funext hγ)
  rw [congrLoop_refl]
  exact conleyZehnderIndex_reflect h hc hcap hΦ hΦσ hcap' hΦ₀ hΦ' hΦ'σ hΦ'Φ q

/-- *Two cap classes differ by a class of the period group.* The Conley–Zehnder indices of two
cap classes of {lean}`γ` differ by minus the degree $`2 c_1` of the class by which they differ. -/
theorem conleyZehnderIndex_sub_conleyZehnderIndex (q' q : SphericalCapClass ω c γ) :
    conleyZehnderIndex h hc hcap hΦ hΦσ q' - conleyZehnderIndex h hc hcap hΦ hΦσ q =
      -(PeriodGroup.degree _ _ (q' -ᵥ q) : ℝ) := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D =>
    rw [conleyZehnderIndex_mk, conleyZehnderIndex_mk, mk_vsub_mk, PeriodGroup.degree_apply,
      SphericalPeriodGroup.chern_ofHomotopyGroup, hc,
      RawCap.conleyZehnderIndex_sub_conleyZehnderIndex]
    push_cast
    ring

/-- Two cap classes of {lean}`γ` have the same Conley–Zehnder index exactly when the class of the
period group by which they differ has first Chern number zero. -/
theorem conleyZehnderIndex_eq_conleyZehnderIndex_iff {q' q : SphericalCapClass ω c γ} :
    conleyZehnderIndex h hc hcap hΦ hΦσ q' = conleyZehnderIndex h hc hcap hΦ hΦσ q ↔
      PeriodGroup.chern _ _ (q' -ᵥ q) = 0 := by
  rw [← sub_eq_zero, conleyZehnderIndex_sub_conleyZehnderIndex, neg_eq_zero,
    PeriodGroup.degree_apply, Int.cast_eq_zero, mul_eq_zero]
  simp

/-- *A cap class is determined by its action and its Conley–Zehnder index.* For a closed $`C^1`
two-form {lean}`α` whose integral over every sphere is the value of {lean}`ω` on its Hurewicz class,
for instance {lean}`σ` itself when {lean}`ω` is its area, and any Hamiltonian {lean}`Ham`, two cap
classes of {lean}`γ` are equal exactly when they have the same capped action and the same
Conley–Zehnder index. -/
theorem eq_iff_action_eq_and_conleyZehnderIndex_eq [CompactSpace M] [I.Boundaryless]
    {α : RoughForm I M ℝ 2} {hα : IsSmoothForm I 1 α} {hdα : mextDeriv α = 0}
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hα hdα a) (Ham : ℝ → M → ℝ)
    {q' q : SphericalCapClass ω c γ} :
    q' = q ↔ action hα hdα hω Ham hcap q' = action hα hdα hω Ham hcap q ∧
      conleyZehnderIndex h hc hcap hΦ hΦσ q' = conleyZehnderIndex h hc hcap hΦ hΦσ q := by
  rw [conleyZehnderIndex_eq_conleyZehnderIndex_iff, eq_iff_action_eq_and_chern_vsub_eq_zero hω]

/-- *The index of a cap class of a nondegenerate orbit is an integer.* If the family {lean}`Φ`
starts at the identity and its endpoint $`\Phi(1)` fixes no nonzero vector, as the linearized flow
along a nondegenerate periodic orbit does, the Conley–Zehnder index of every cap class of {lean}`γ`
is an integer. -/
theorem exists_int_conleyZehnderIndex_eq (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0)
    (q : SphericalCapClass ω c γ) : ∃ k : ℤ, conleyZehnderIndex h hc hcap hΦ hΦσ q = k := by
  induction q using induction_on with
  | h D =>
    rw [conleyZehnderIndex_mk]
    exact RawCap.exists_int_conleyZehnderIndex_eq h hcap hΦ hΦσ hΦ₀ hΦ₁ D

/-- *The parity of the index of a cap class.* If {lean}`Φ` starts at the identity and its end value
is an endomorphism {lean}`P` of $`T_{\gamma 0} M` without the eigenvalue $`1`, as for the linearized
flow along a nondegenerate periodic orbit, then the Conley–Zehnder index of every cap class of
{lean}`γ` is an integer $`k` with $`(-1)^{n - k} = \operatorname{sign} \det(1 - P)`, where $`2 n` is
the dimension of {lean}`M`. -/
theorem exists_int_conleyZehnderIndex_eq_and_negOnePow_eq (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)} (hP : ∀ v, Φ 1 v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) (q : SphericalCapClass ω c γ) :
    ∃ k : ℤ, conleyZehnderIndex h hc hcap hΦ hΦσ q = k ∧
      ((((Module.finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) := by
  induction q using induction_on with
  | h D =>
    rw [conleyZehnderIndex_mk]
    exact RawCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq h hcap hΦ hΦσ hΦ₀ hP hPdet D

/-- The *grading* of a cap class: the nearest integer to its Conley–Zehnder index. When {lean}`Φ`
starts at the identity and $`\Phi(1)` fixes no nonzero vector, as for the linearized flow along a
nondegenerate one-periodic orbit, it is the index itself
({forward}`TauCeti.Floer.SphericalCapClass.grading_eq`), and it is the grading $`\mu` of the capped
orbit in capped Hamiltonian Floer theory. Taking the nearest integer makes the recapping laws hold
for every {lean}`Φ`. -/
def grading (q : SphericalCapClass ω c γ) : ℤ :=
  round (conleyZehnderIndex h hc hcap hΦ hΦσ q)

/-- The defining equation of {name}`TauCeti.Floer.SphericalCapClass.grading`. -/
theorem grading_def (q : SphericalCapClass ω c γ) :
    grading h hc hcap hΦ hΦσ q = round (conleyZehnderIndex h hc hcap hΦ hΦσ q) :=
  (rfl)

/-- At a nondegenerate orbit the grading of a cap class is its Conley–Zehnder index. -/
theorem grading_eq (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0)
    (q : SphericalCapClass ω c γ) :
    (grading h hc hcap hΦ hΦσ q : ℝ) = conleyZehnderIndex h hc hcap hΦ hΦσ q := by
  obtain ⟨k, hk⟩ := exists_int_conleyZehnderIndex_eq h hc hcap hΦ hΦσ hΦ₀ hΦ₁ q
  rw [grading_def, hk, round_intCast]

/-- *The parity of the grading.* If {lean}`Φ` starts at the identity and ends at an endomorphism
{lean}`P` of $`T_{\gamma 0} M` without the eigenvalue $`1`, then
$`(-1)^{n + \mu} = \operatorname{sign} \det(1 - P)` for the grading $`\mu` of every cap class of
{lean}`γ`, where $`2 n` is the dimension of {lean}`M`; equivalently
$`(-1)^{n - \mu} = \operatorname{sign} \det(1 - P)`. In particular the parity of $`n + \mu` is the
same for all cap classes of {lean}`γ`. -/
theorem negOnePow_add_grading (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)} (hP : ∀ v, Φ 1 v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) (q : SphericalCapClass ω c γ) :
    ((((Module.finrank ℝ E / 2 : ℕ) : ℤ) + grading h hc hcap hΦ hΦσ q).negOnePow : ℤ) =
      SignType.sign (LinearMap.det (1 - P)) := by
  obtain ⟨k, hk, hpar⟩ :=
    exists_int_conleyZehnderIndex_eq_and_negOnePow_eq h hc hcap hΦ hΦσ hΦ₀ hP hPdet q
  rwa [grading_def, hk, round_intCast, Int.negOnePow_add, ← Int.negOnePow_neg k,
    ← Int.negOnePow_add, ← sub_eq_add_neg]

/-- *Two cap classes differ by a class of the period group.* The gradings of two cap classes of
{lean}`γ` differ by minus the degree $`2 c_1` of the class by which they differ. -/
theorem grading_sub_grading (q' q : SphericalCapClass ω c γ) :
    grading h hc hcap hΦ hΦσ q' - grading h hc hcap hΦ hΦσ q =
      -PeriodGroup.degree _ _ (q' -ᵥ q) := by
  have hq : conleyZehnderIndex h hc hcap hΦ hΦσ q' = conleyZehnderIndex h hc hcap hΦ hΦσ q +
      ((-PeriodGroup.degree _ _ (q' -ᵥ q) : ℤ) : ℝ) := by
    rw [Int.cast_neg, ← conleyZehnderIndex_sub_conleyZehnderIndex h hc hcap hΦ hΦσ q' q]
    ring
  rw [grading_def, grading_def, hq, round_add_intCast]
  ring

/-- *The reflection identity for gradings.* At a nondegenerate orbit, with {lean}`Φ'` along the
reversed loop as in {name}`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_reflect`, the grading
of the reflected cap class is minus the grading of the cap class:
$`\mu_{H^\vee}(\text{reflected cap}) = -\mu_H(\text{cap})`. -/
theorem grading_reflect (hcap' : ∃ u, IsSmoothBasedCap I γ.symm u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = v → v = 0)
    {Φ' : ∀ t, TangentSpace I (γ.symm 0) ≃L[ℝ] TangentSpace I (γ.symm t)}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ.symm 0) ↦
      (⟨γ.symm q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ.symm t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ.symm 0) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) (q : SphericalCapClass ω c γ) :
    grading h hc hcap' hΦ' hΦ'σ (reflect q) = -grading h hc hcap hΦ hΦσ q := by
  obtain ⟨k, hk⟩ := exists_int_conleyZehnderIndex_eq h hc hcap hΦ hΦσ hΦ₀ hΦ₁ q
  rw [grading_def, grading_def,
    conleyZehnderIndex_reflect h hc hcap hΦ hΦσ hcap' hΦ₀ hΦ' hΦ'σ hΦ'Φ, hk, ← Int.cast_neg,
    round_intCast, round_intCast]

/-- Two cap classes of {lean}`γ` have the same grading exactly when the class of the period group by
which they differ has first Chern number zero. -/
theorem grading_eq_grading_iff {q' q : SphericalCapClass ω c γ} :
    grading h hc hcap hΦ hΦσ q' = grading h hc hcap hΦ hΦσ q ↔
      PeriodGroup.chern _ _ (q' -ᵥ q) = 0 := by
  rw [← sub_eq_zero, grading_sub_grading, neg_eq_zero, PeriodGroup.degree_apply, mul_eq_zero]
  simp

/-- *A cap class is determined by its action and its grading.* For a closed $`C^1` two-form
{lean}`α` whose integral over every sphere is the value of {lean}`ω` on its Hurewicz class and any
Hamiltonian {lean}`Ham`, two cap classes of {lean}`γ` are equal exactly when they have the same
capped action and the same grading. -/
theorem eq_iff_action_eq_and_grading_eq [CompactSpace M] [I.Boundaryless]
    {α : RoughForm I M ℝ 2} {hα : IsSmoothForm I 1 α} {hdα : mextDeriv α = 0}
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hα hdα a) (Ham : ℝ → M → ℝ)
    {q' q : SphericalCapClass ω c γ} :
    q' = q ↔ action hα hdα hω Ham hcap q' = action hα hdα hω Ham hcap q ∧
      grading h hc hcap hΦ hΦσ q' = grading h hc hcap hΦ hΦσ q := by
  rw [grading_eq_grading_iff, eq_iff_action_eq_and_chern_vsub_eq_zero hω]

variable [PathConnectedSpace M]

/-- *The recapping law on cap classes.* Recapping a cap class by a class {lean}`B` of the period
group lowers its Conley–Zehnder index by the degree $`2 c_1(B)` of {lean}`B`. -/
@[simp]
theorem conleyZehnderIndex_vadd (B : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    conleyZehnderIndex h hc hcap hΦ hΦσ (B +ᵥ q) =
      -(PeriodGroup.degree _ _ B : ℝ) + conleyZehnderIndex h hc hcap hΦ hΦσ q :=
  lift_vadd _ _ _ B q

/-- *The recapping law of the grading.* Recapping a cap class by a class {lean}`B` of the period
group lowers its grading by the degree $`2 c_1(B)` of {lean}`B`, as it lowers the capped action by
the area of {lean}`B` ({name}`TauCeti.Floer.SphericalCapClass.action_vadd`). -/
@[simp]
theorem grading_vadd (B : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    grading h hc hcap hΦ hΦσ (B +ᵥ q) = -PeriodGroup.degree _ _ B + grading h hc hcap hΦ hΦσ q := by
  rw [grading_def, grading_def, conleyZehnderIndex_vadd, ← Int.cast_neg, round_intCast_add]

end SphericalCapClass

end TauCeti.Floer
