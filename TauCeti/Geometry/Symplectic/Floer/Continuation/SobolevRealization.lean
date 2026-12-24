/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator of a continuation cylinder on $`W^{1,2}`

A Floer continuation cylinder from $`H_-` to $`H_+` solves the Floer equation for the $`s`-dependent
Hamiltonian {name}`TauCeti.Floer.continuationHomotopy` of H₋ and H₊, which is $`H_-` for $`s \le 0`
and $`H_+` for $`s \ge 1`, with the almost complex structures
{name}`TauCeti.Floer.continuationAlmostComplex` of h₀, J₋ and J₊, which are $`J_-` for $`s \le 0`
and $`J_+` for $`s \ge 1`. Counts of rigid continuation cylinders define the continuation maps
between Floer complexes of different Hamiltonians, and their regularity is a statement about the
linearized operator $`D_u` of this datum.

This file realizes $`D_u` along a continuation cylinder $`u` asymptotic to nondegenerate
one-periodic orbits $`x_-` of $`H_-` at $`-\infty` and $`x_+` of $`H_+` at $`+\infty` as the bounded
operator {name}`TauCeti.SymplecticForm.floerSobolevOperator` with exponent $`2` from
$`W^{1,2}(\mathbb{R} \times S^1, V)` to $`L^2(\mathbb{R} \times S^1, V)`, and proves that

* its coefficients are essentially bounded on the cylinder
  ({forward}`TauCeti.SymplecticForm.memLp_floerJetCoeff_continuationHomotopy`), so that it acts on
  the jet of a test section as $`D_u`;
* it has finite-dimensional kernel
  ({forward}`TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator_continuationHomotopy`);
* it has closed range
  ({forward}`TauCeti.SymplecticForm.isClosed_range_floerSobolevOperator_continuationHomotopy`);
* in a unitary trivialization, where $`V` is a complex inner product space with
  $`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, it is Fredholm for all families
  $`J_-`, $`J_+` of compatible almost complex structures
  ({forward}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_continuationHomotopy`), of index
  $`\operatorname{CZ}(H_+, x_+) - \operatorname{CZ}(H_-, x_-)`
  ({forward (full := TauCeti.SymplecticForm.index_floerSobolevOperator_continuationHomotopy_eq_orbitConleyZehnderIndex_sub)}`index_floerSobolevOperator_continuationHomotopy_eq_orbitConleyZehnderIndex_sub`).

The first three are the cases $`R = 1` of the corresponding statements for Floer data cylindrical
near the ends in {module}`TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization`, whose input is the
semi-Fredholm estimate of {module}`TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm`. The
semi-Fredholm estimate for the formal adjoint $`D_u^*` on $`C^2` covector fields, for Floer data
cylindrical near the ends such as continuation data, is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint")}`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearizationAdjoint_add_of_cylindrical`,
the version for such data of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint")}`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearizationAdjoint_add`.
In a unitary trivialization the Fredholm property follows from a parametrix built from the
invertible end models, without the adjoint
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix")}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical`
in {module}`TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix`), and the deformation of the
almost complex structures in {module}`TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm` extends it
to every compatible $`J`; the continuation datum is cylindrical near the ends and compatible
wherever $`J_-` and $`J_+` are ({name}`TauCeti.Floer.compatible_continuationAlmostComplex`). Its
index is the difference $`\operatorname{CZ}(H_+, x_+) - \operatorname{CZ}(H_-, x_-)` of the
Conley–Zehnder indices of the asymptotic orbits, by the index formula for data cylindrical near the
ends ({name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`). So
the index is zero, as for a rigid continuation cylinder, exactly when the two asymptotic orbits have
the same Conley–Zehnder index.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the Fredholm property of the linearized operator and
  on continuation maps.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate and Peetre's argument.
-/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The coefficients of the linearized Floer operator along a continuation cylinder are bounded.*
Let $`H_-`, $`H_+` be jointly $`C^2` Hamiltonians and $`{J_-}_t(y)`, $`{J_+}_t(y)` be $`C^1`
families of {lean}`ω`-tame almost complex structures. Let {lean}`u` be a $`C^1` map whose loops
converge uniformly at both ends, with slice defect $`\partial t u - X_{{H_-}_t}(u)` tending
uniformly to zero at $`-\infty` and $`\partial t u - X_{{H_+}_t}(u)` at $`+\infty`. Then the
coefficient field on jets of the linearized Floer operator of the continuation datum
$`K = H_{(s, t)} dt`, $`H = \operatorname{continuationHomotopy}(H_-, H_+)`, with the continuation
homotopy of almost complex structures from $`J_-` to $`J_+`, is essentially bounded on the cylinder.
-/
theorem memLp_floerJetCoeff_continuationHomotopy (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {hJmt : ∀ t x, ω.Tames (Jm t x)}
    {hJpt : ∀ t x, ω.Tames (Jp t x)}
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hm Hp : ℝ → V → ℝ} (hHm : ContDiff ℝ 2 (Function.uncurry Hm))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xm xp : ℝ → V} {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    MemLp (ω.floerJetCoeff
      (fun w y ↦ (continuationAlmostComplex h₀ Jm Jp hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) u) ∞ stripMeasure :=
  ω.memLp_floerJetCoeff_of_cylindrical
    (isCylindricalNearEnds_continuationHomotopy h₀ hJm hJp hHm hHp u) hu hHm hJm huxm hδm hHp hJp
    huxp hδp

/-- *The linearized Floer operator along a continuation cylinder has finite-dimensional kernel on
$`W^{1,2}`.* Under the hypotheses of the semi-Fredholm estimate
{name}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_continuationHomotopy_add` (a
map {lean}`u` along which the continuation homotopy of almost complex structures is
{lean}`ω`-compatible, asymptotic at $`-\infty` to a nondegenerate one-periodic orbit $`x_-` of
$`H_-` and at $`+\infty` to a nondegenerate one-periodic orbit $`x_+` of $`H_+`), the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, V) \to L^2(\mathbb{R} \times S^1, V)` of the linearized Floer
operator of the continuation datum has finite-dimensional kernel. -/
theorem finiteDimensional_ker_floerSobolevOperator_continuationHomotopy (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {hJmt : ∀ t x, ω.Tames (Jm t x)}
    {hJpt : ∀ t x, ω.Tames (Jp t x)}
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hm Hp : ℝ → V → ℝ} {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t))) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (continuationAlmostComplex h₀ Jm Jp hJmt hJpt z (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (continuationAlmostComplex h₀ Jm Jp hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) u).ker :=
  ω.finiteDimensional_ker_floerSobolevOperator_of_cylindrical
    (isCylindricalNearEnds_continuationHomotopy h₀ hJm hJp hHm hHp u) hu hJu hXm hHm hxm hndm hJm
    hJxm huxm hδm hXp hHp hxp hndp hJp hJxp huxp hδp

/-- *The linearized Floer operator along a continuation cylinder has closed range on $`W^{1,2}`.*
Under the hypotheses of {name}`finiteDimensional_ker_floerSobolevOperator_continuationHomotopy`, the
realization $`D_u : W^{1,2}(\mathbb{R} \times S^1, V) \to L^2(\mathbb{R} \times S^1, V)` of the
linearized Floer operator of the continuation datum has closed range. -/
theorem isClosed_range_floerSobolevOperator_continuationHomotopy (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {hJmt : ∀ t x, ω.Tames (Jm t x)}
    {hJpt : ∀ t x, ω.Tames (Jp t x)}
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hm Hp : ℝ → V → ℝ} {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t))) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (continuationAlmostComplex h₀ Jm Jp hJmt hJpt z (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    IsClosed ((ω.floerSobolevOperator 2
      (fun w y ↦ (continuationAlmostComplex h₀ Jm Jp hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) u).range : Set (Lp V 2 stripMeasure)) :=
  ω.isClosed_range_floerSobolevOperator_of_cylindrical
    (isCylindricalNearEnds_continuationHomotopy h₀ hJm hJp hHm hHp u) hu hJu hXm hHm hxm hndm hJm
    hJxm huxm hδm hXp hHp hxp hndp hJp hJxp huxp hδp

section Unitary

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The linearized Floer operator of a continuation cylinder is Fredholm.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`J_-` and $`J_+` be $`C^1` families of
{lean}`ω`-compatible almost complex structures, and let $`H_-`, $`H_+` be one-periodic, jointly
$`C^3` time-dependent Hamiltonians whose suspended vector fields are globally Lipschitz, with
one-periodic orbits $`x_-` of $`H_-` and $`x_+` of $`H_+` whose initial points are nondegenerate
fixed points of the time-one maps. Let {lean}`u` be a $`C^1` map whose loops converge uniformly to
$`x_-` at $`-\infty` and to $`x_+` at $`+\infty`, with slice defects
$`\partial_t u - X_{H^\pm_t}(u)` tending uniformly to zero at the corresponding end. Then the
realization $`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the
linearized Floer operator of the continuation datum from $`H_-` to $`H_+` is Fredholm. -/
theorem isFredholm_floerSobolevOperator_continuationHomotopy (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J₀ : AlmostComplexStructure F}
    (h₀ : ω.Compatible J₀) {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {hJmt : ∀ t x, ω.Tames (Jm t x)} {hJpt : ∀ t x, ω.Tames (Jp t x)}
    (hJm : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmc : ∀ t x, ω.Compatible (Jm t x)) (hJpc : ∀ t x, ω.Compatible (Jp t x))
    {Hm Hp : ℝ → F → ℝ} {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (Function.uncurry Hm)) (hHmper : Function.Periodic Hm 1)
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (Function.uncurry Hp)) (hHpper : Function.Periodic Hp 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Function.Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Function.Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2
      (fun w y ↦ (continuationAlmostComplex h₀ Jm Jp hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) u).IsFredholm :=
  ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω
    (isCylindricalNearEnds_continuationHomotopy h₀ hJm hJp (hHm.of_le (by norm_num))
      (hHp.of_le (by norm_num)) u)
    (contDiff_continuationAlmostComplex h₀ hJm hJp) contDiff_const
    (contDiff_uncurry_continuationHomotopy (hHm.of_le (by norm_num)) (hHp.of_le (by norm_num)))
    (fun _ _ ↦ compatible_continuationAlmostComplex h₀ (hJmc _ _) (hJpc _ _)) hu hXm hHm hHmper
    hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp

/-- *The index of the linearized Floer operator of a continuation cylinder.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_continuationHomotopy`, the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the linearized Floer
operator of the continuation datum from $`H_-` to $`H_+` has index
$`\operatorname{CZ}(H_+, x_+) - \operatorname{CZ}(H_-, x_-)`, the difference of the Conley–Zehnder
indices of the asymptotic orbits ({name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex`). -/
theorem index_floerSobolevOperator_continuationHomotopy_eq_orbitConleyZehnderIndex_sub
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J₀ : AlmostComplexStructure F}
    (h₀ : ω.Compatible J₀) {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {hJmt : ∀ t x, ω.Tames (Jm t x)} {hJpt : ∀ t x, ω.Tames (Jp t x)}
    (hJm : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmc : ∀ t x, ω.Compatible (Jm t x)) (hJpc : ∀ t x, ω.Compatible (Jp t x))
    {Hm Hp : ℝ → F → ℝ} {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (Function.uncurry Hm)) (hHmper : Function.Periodic Hm 1)
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (Function.uncurry Hp)) (hHpper : Function.Periodic Hp 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Function.Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Function.Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ((ω.floerSobolevOperator 2
      (fun w y ↦ (continuationAlmostComplex h₀ Jm Jp hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy Hm Hp) u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) :=
  ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω
    (isCylindricalNearEnds_continuationHomotopy h₀ hJm hJp (hHm.of_le (by norm_num))
      (hHp.of_le (by norm_num)) u)
    (contDiff_continuationAlmostComplex h₀ hJm hJp) contDiff_const
    (contDiff_uncurry_continuationHomotopy (hHm.of_le (by norm_num)) (hHp.of_le (by norm_num)))
    (fun _ _ ↦ compatible_continuationAlmostComplex h₀ (hJmc _ _) (hJpc _ _)) hu hXm hHm hHmper
    hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp

end Unitary

end TauCeti.SymplecticForm
