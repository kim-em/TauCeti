/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ModeSobolev
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Data.SignType.Basic
import TauCeti.LinearAlgebra.LinearMap.RegularRestriction
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit-torus operator on maps periodic along the circle factor

Let $`\gamma` be a closed orbit of the suspension flow of a surface diffeomorphism and
$`C = S^1 \times \gamma` its orbit torus in $`S^1 \times Y_{\varphi}`. In a unitary trivialization
of the normal bundle, the normal operator of $`C` is independent of the circle coordinate $`s`,

$`D u = \partial s u + A u`,  $`A \zeta = J_0 (\zeta' - S \zeta)`,

where the asymptotic operator $`A` acts on loops in the coordinate $`t` of period $`T`, $`J_0` is
the complex structure of the fibre $`F` (multiplication by $`I`) and $`S` is a loop of real-linear
maps, infinitesimally symplectic for $`\operatorname{Im} \langle \cdot, \cdot \rangle`. Of the four
real sign characters of the torus, the two untwisted along the circle factor make $`D` act on maps
periodic of period $`\mathcal{l}` in $`s`. This file realizes the one untwisted along $`\gamma` as
well, acting on maps periodic in $`t`, on Sobolev spaces, and reduces it to the loop operator
$`L_S \zeta = \zeta' - S \zeta` of
{module}`TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine`, so to the return map
$`P = \Psi(T)` of $`w' = S w`. In the geometric application $`P` is conjugate to the linearized
return map of the orbit
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization")}`TauCeti.comp_dysonSeriesLeft_frameConnection`),
and the result is the comparison of the untwisted orbit-torus operator with $`\det (1 - P)`.

*The splitting.* A map periodic in $`s` is the sum of its $`s`-independent mode $`a_0(t)` and of its
modes $`\cos(\omega_k(s), a_k) + \sin(\omega_k(s), b_k)` of frequencies
$`\omega_k = 2(k + 1)\pi/\mathcal{l}`. The operator preserves this splitting: on the
$`s`-independent mode it is the asymptotic operator $`A`, and on the others it is
{name}`TauCeti.torusModeOperator`. So $`D = A \oplus D'` ({forward}`TauCeti.periodicTorusOperator`),
as a bounded real-linear map from $`H^1(F) \times H^1_{\ne0}` to $`H^0(F) \times L^2_{\ne0}`, and
$`D'` is invertible for every infinitesimally symplectic loop
({name}`TauCeti.isInvertible_torusModeOperator_periodic`).

*The comparison.* It uses only that $`D'` is invertible, so it is proved once for
$`(J_0 L_S) \oplus B` with any invertible $`B` ({forward}`TauCeti.kerProdMapLoopOperatorEquiv`,
{forward}`TauCeti.quotientRangeProdMapLoopOperatorEquiv`,
{forward}`TauCeti.detLineProdMapLoopOperatorEquiv`,
{forward}`TauCeti.isInvertible_prodMap_loopOperator_iff_det_ne_zero` and the lemmas beside them);
the operators on finite covers of the torus are of this form too. Including the first factor,
$`a \mapsto (a, 0)` on the domains and $`w \mapsto (J_0 w, 0)` on the targets, intertwines $`L_S`
with $`(J_0 L_S) \oplus B`. Since $`B` is bijective, these inclusions induce isomorphisms of kernels
and cokernels ({name}`LinearMap.kerEquivOfRegular`, {name}`LinearMap.cokerEquivOfRegular`). For
$`D`:

* {forward}`TauCeti.kerPeriodicTorusOperatorEquiv`: $`\ker D \simeq \ker L_S`, $`x \mapsto x_0`;
* {forward}`TauCeti.quotientRangePeriodicTorusOperatorEquiv`:
  $`\operatorname{coker}(D) \simeq \operatorname{coker}(L_S)`, $`[z] \mapsto [-J_0 z_0]`.

Composed with {name}`TauCeti.CircleSobolev.kerLoopOperatorEquiv` and
{name}`TauCeti.CircleSobolev.quotientRangeLoopOperatorEquiv`, they identify the determinant line of
$`D` with that of $`1 - P` ({forward}`TauCeti.detLinePeriodicTorusOperatorEquiv`). Consequently $`D`
is Fredholm of index zero ({forward}`TauCeti.isFredholm_periodicTorusOperator`,
{forward}`TauCeti.index_periodicTorusOperator`), it is invertible exactly when $`\det (1 - P) \ne 0`
({forward}`TauCeti.isInvertible_periodicTorusOperator_iff_det_ne_zero`), and then the orientation of
its determinant line induced by $`1 - P` and the one given by bijectivity differ by the sign of
$`\det (1 - P)` ({forward}`TauCeti.sign_detLineEndEquiv_detLinePeriodicTorusOperatorEquiv`). For
$`S = 0` the operator $`\partial s + J_0 \partial t` is complex linear
({forward}`TauCeti.periodicTorusOperator_zero_apply_smul`), and so is the operator of every loop
whose loop operator is complex linear ({forward}`TauCeti.periodicTorusOperator_apply_smul`).

The twist along $`\gamma` by the sign $`-1`, whose loop operator acts on maps antiperiodic in $`t`,
is the operator of the loop
{name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.Antiperiodic")}`TauCeti.CircleSobolev.antiperiodicGaugeLoop`
applied to $`T` and $`S`; its comparison with $`\det (1 + P)` is in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.OrbitTwistSobolev`. Finite
covers of the torus are treated in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Cover` and
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SkewCover`.

## Main definitions

* {forward}`TauCeti.kerProdMapLoopOperatorEquiv`,
  {forward}`TauCeti.quotientRangeProdMapLoopOperatorEquiv`,
  {forward}`TauCeti.detLineProdMapLoopOperatorEquiv`: the kernel, cokernel and determinant line of
  $`(J_0 L_S) \oplus B`, for an invertible $`B`, are those of $`L_S` and of $`1 - \Psi(T)`.
* {forward_lean (ns := TauCeti)}`periodicTorusOperator T ℓ S`: the operator
  $`\partial s + J_0 (\partial t - S)` on maps periodic in $`s`.
* {forward}`TauCeti.kerPeriodicTorusOperatorEquiv`,
  {forward}`TauCeti.quotientRangePeriodicTorusOperatorEquiv`: its kernel and cokernel are those of
  $`L_S`.
* {forward}`TauCeti.detLinePeriodicTorusOperatorEquiv`: its determinant line is that of
  $`1 - \Psi(T)`.

## Main results

* {forward}`TauCeti.isInvertible_prodMap_loopOperator_iff_det_ne_zero`,
  {forward}`TauCeti.sign_detLineEndEquiv_detLineProdMapLoopOperatorEquiv`: the Fredholm alternative
  and the comparison of orientations for $`(J_0 L_S) \oplus B`.
* {forward}`TauCeti.isFredholm_periodicTorusOperator`,
  {forward}`TauCeti.index_periodicTorusOperator`: it is Fredholm of index zero.
* {forward}`TauCeti.isInvertible_periodicTorusOperator_iff_det_ne_zero`: it is invertible exactly
  when $`\det (1 - \Psi(T)) \ne 0`.
* {forward}`TauCeti.detLineEndEquiv_detLinePeriodicTorusOperatorEquiv`,
  {forward}`TauCeti.sign_detLineEndEquiv_detLinePeriodicTorusOperatorEquiv`: for bijective $`D`, the
  two orientations of its determinant line differ by the sign of $`\det (1 - \Psi(T))`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893 (the twisted normal operators of tori and their
  determinant signs).
* D. Salamon, _Lectures on Floer homology_, in Symplectic Geometry and Topology, IAS/Park City Math.
  Ser. 7 (1999), Lecture 2 (the operator $`J_0 \partial t + S` and the return map).
-/

public section

noncomputable section

open Complex
open LinearMap (ker range)
open scoped Real ENNReal lp

namespace TauCeti

open CircleSobolev

/-- The `L²` space of mode sequences, the target of `TauCeti.torusModeOperator`. -/
local notation "𝕐[" F "]" => ℓ²(ℕ, WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F))

/-! ### The asymptotic operator beside an invertible operator -/

section ProdMap

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] (S : C(AddCircle T, F →L[ℝ] F))
  {B : E →L[ℝ] E'}

/-- A finite-dimensional complex space is complete, as the Sobolev spaces below need. -/
local instance instCompleteSpaceProdMapLoopOperator : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- The inclusion $`a \mapsto (a, 0)` of the domain of $`L_S` into that of $`(J_0 L_S) \oplus B`. -/
private abbrev constModeDomain : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 1 F × E :=
  LinearMap.inl ℝ _ _

/-- The inclusion $`w \mapsto (J_0 w, 0)` of the target of $`L_S` into that of
$`(J_0 L_S) \oplus B`. -/
private abbrev constModeTarget : CircleSobolev 0 F →ₗ[ℝ] CircleSobolev 0 F × E' :=
  LinearMap.inl ℝ _ _ ∘ₗ (I • LinearMap.id)

/-- The inclusions of the first factor intertwine $`L_S` with $`(J_0 L_S) \oplus B`. -/
private theorem constModeTarget_comp_loopOperator (B : E →L[ℝ] E') :
    constModeTarget (E' := E') ∘ₗ
        (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F) =
      ((I • loopOperator T S).prodMap B).toLinearMap ∘ₗ constModeDomain := by
  ext a <;> simp

omit [FiniteDimensional ℂ F] in
private theorem injective_constModeTarget :
    Function.Injective (constModeTarget (F := F) (E' := E')) :=
  fun _ _ h ↦ smul_right_injective _ I_ne_zero (congrArg Prod.fst h)

/-- An element whose image under $`(J_0 L_S) \oplus B` lies in the first factor lies itself in the
first factor, since {lean}`B` is injective. -/
private theorem mem_range_constModeDomain (hB : B.IsInvertible) (x : CircleSobolev 1 F × E)
    (hx : ((I • loopOperator T S).prodMap B).toLinearMap x ∈ range constModeTarget) :
    x ∈ range constModeDomain := by
  obtain ⟨w, hw⟩ := hx
  have h2 : B x.2 = 0 := by simpa using (congrArg Prod.snd hw).symm
  exact ⟨x.1, Prod.ext rfl ((map_eq_zero_iff _ hB.injective).1 h2).symm⟩

/-- The target of $`(J_0 L_S) \oplus B` is spanned by its range and the first factor, since
{lean}`B` is surjective. -/
private theorem range_constModeTarget_sup_range (hB : B.IsInvertible) :
    range constModeTarget ⊔ range ((I • loopOperator T S).prodMap B).toLinearMap = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ ?_
  obtain ⟨b, hb⟩ := hB.surjective z.2
  refine Submodule.mem_sup.2
    ⟨(z.1, 0), ⟨(-I) • z.1, by simp [smul_smul]⟩, (0, z.2), ⟨(0, b), by simp [hb]⟩, by simp⟩

/-- *The kernel of the asymptotic operator beside an invertible operator.* For an invertible
{lean}`B`, taking the first component is a linear equivalence from the kernel of
$`(J_0 L_S) \oplus B` onto the kernel of $`L_S \zeta = \zeta' - S \zeta`
({forward}`TauCeti.coe_kerProdMapLoopOperatorEquiv_apply`); the kernel elements have no second
component. -/
def kerProdMapLoopOperatorEquiv (hB : B.IsInvertible) :
    ker ((I • loopOperator T S).prodMap B).toLinearMap ≃ₗ[ℝ]
      ker (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F) :=
  (LinearMap.kerEquivOfRegular (constModeTarget_comp_loopOperator T S B)
    LinearMap.inl_injective injective_constModeTarget (mem_range_constModeDomain T S hB)).symm

/-- The kernel elements of $`(J_0 L_S) \oplus B` have no second component: the inverse of
{name}`TauCeti.kerProdMapLoopOperatorEquiv` sends {lean}`a` to $`(a, 0)`. -/
theorem kerProdMapLoopOperatorEquiv_symm_apply (hB : B.IsInvertible)
    (a : ker (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F)) :
    ((kerProdMapLoopOperatorEquiv T S hB).symm a : CircleSobolev 1 F × E) =
      ((a : CircleSobolev 1 F), 0) := by
  rw [kerProdMapLoopOperatorEquiv, LinearEquiv.symm_symm, LinearMap.coe_kerEquivOfRegular_apply]
  rfl

theorem coe_kerProdMapLoopOperatorEquiv_apply (hB : B.IsInvertible)
    (x : ker ((I • loopOperator T S).prodMap B).toLinearMap) :
    (kerProdMapLoopOperatorEquiv T S hB x : CircleSobolev 1 F) = x.val.1 := by
  conv_rhs => rw [← (kerProdMapLoopOperatorEquiv T S hB).symm_apply_apply x,
    kerProdMapLoopOperatorEquiv_symm_apply]

/-- *The cokernel of the asymptotic operator beside an invertible operator.* For an invertible
{lean}`B`, $`z \mapsto -J_0 z_1` on the first component induces a linear equivalence from the
cokernel of $`(J_0 L_S) \oplus B` onto the cokernel of $`L_S \zeta = \zeta' - S \zeta`
({forward}`TauCeti.quotientRangeProdMapLoopOperatorEquiv_mk`). -/
def quotientRangeProdMapLoopOperatorEquiv (hB : B.IsInvertible) :
    ((CircleSobolev 0 F × E') ⧸ range ((I • loopOperator T S).prodMap B).toLinearMap) ≃ₗ[ℝ]
      CircleSobolev 0 F ⧸ range (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F) :=
  (LinearMap.cokerEquivOfRegular (constModeTarget_comp_loopOperator T S B)
    injective_constModeTarget (mem_range_constModeDomain T S hB)
    (range_constModeTarget_sup_range T S hB)).symm

/-- On the class of {lean}`z`, {name}`TauCeti.quotientRangeProdMapLoopOperatorEquiv` is the class of
$`-J_0 z_1`, where $`z_1` is the first component of {lean}`z`. -/
theorem quotientRangeProdMapLoopOperatorEquiv_mk (hB : B.IsInvertible)
    (z : CircleSobolev 0 F × E') :
    quotientRangeProdMapLoopOperatorEquiv T S hB (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((-I) • z.1) := by
  -- The second component of `z` lies in the range, since `B` is surjective.
  obtain ⟨b, hb⟩ := hB.surjective z.2
  have hz : (Submodule.Quotient.mk z :
      (CircleSobolev 0 F × E') ⧸ range ((I • loopOperator T S).prodMap B).toLinearMap) =
      Submodule.Quotient.mk (constModeTarget ((-I) • z.1)) := by
    rw [Submodule.Quotient.eq]
    exact ⟨(0, b), Prod.ext (by simp [smul_smul]) (by simp [hb])⟩
  rw [hz]
  exact LinearMap.cokerEquivOfRegular_symm_mk _ _ _ _ _

/-- *The determinant line of the asymptotic operator beside an invertible operator.* For an
invertible {lean}`B`, the isomorphisms of kernels and cokernels of $`(J_0 L_S) \oplus B` with those
of $`L_S \zeta = \zeta' - S \zeta` ({name}`TauCeti.kerProdMapLoopOperatorEquiv`,
{name}`TauCeti.quotientRangeProdMapLoopOperatorEquiv`), followed by those of $`L_S` with
$`1 - \Psi(T)` ({name}`TauCeti.CircleSobolev.kerLoopOperatorEquiv`,
{name}`TauCeti.CircleSobolev.quotientRangeLoopOperatorEquiv`), identify the determinant line of
$`(J_0 L_S) \oplus B` with the determinant line of $`1 - \Psi(T)`, where
$`\Psi` is {name}`TauCeti.dysonSeriesLeft` of $`S`. -/
def detLineProdMapLoopOperatorEquiv (hB : B.IsInvertible) :
    ((I • loopOperator T S).prodMap B).toLinearMap.detLine ≃ₗ[ℝ]
      (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)).detLine :=
  LinearMap.detLineCongrKerCoker
    ((kerProdMapLoopOperatorEquiv T S hB).trans (kerLoopOperatorEquiv T S))
    ((quotientRangeProdMapLoopOperatorEquiv T S hB).trans (quotientRangeLoopOperatorEquiv T S))

/-- {name}`TauCeti.detLineProdMapLoopOperatorEquiv` is the isomorphism of determinant lines induced
by the isomorphisms of kernels and cokernels with those of $`1 - \Psi(T)`. -/
theorem detLineProdMapLoopOperatorEquiv_def (hB : B.IsInvertible) :
    detLineProdMapLoopOperatorEquiv T S hB =
      LinearMap.detLineCongrKerCoker
        ((kerProdMapLoopOperatorEquiv T S hB).trans (kerLoopOperatorEquiv T S))
        ((quotientRangeProdMapLoopOperatorEquiv T S hB).trans
          (quotientRangeLoopOperatorEquiv T S)) :=
  (rfl)

/-- {name}`TauCeti.detLineProdMapLoopOperatorEquiv` is the transport along the isomorphisms of
kernels and cokernels with those of $`L_S` ({name}`TauCeti.kerProdMapLoopOperatorEquiv`,
{name}`TauCeti.quotientRangeProdMapLoopOperatorEquiv`), followed by the identification of the
determinant line of $`L_S` with that of $`1 - \Psi(T)`
({name}`TauCeti.CircleSobolev.detLineLoopOperatorEquiv`). -/
theorem detLineProdMapLoopOperatorEquiv_eq_trans (hB : B.IsInvertible) :
    detLineProdMapLoopOperatorEquiv T S hB =
      (LinearMap.detLineCongrKerCoker (kerProdMapLoopOperatorEquiv T S hB)
        (quotientRangeProdMapLoopOperatorEquiv T S hB)).trans
        (detLineLoopOperatorEquiv T S) := by
  rw [detLineLoopOperatorEquiv_def, ← LinearMap.detLineCongrKerCoker_trans]
  rfl

/-- *The asymptotic operator beside an invertible operator is Fredholm.* It is the direct sum of
the Fredholm operator $`J_0 L_S` and an invertible operator. -/
theorem isFredholm_prodMap_loopOperator (hB : B.IsInvertible) :
    ((I • loopOperator T S).prodMap B).IsFredholm :=
  (isFredholm_I_smul_loopOperator T S).prodMap hB.isFredholm

/-- *Continuous dependence on the loop and the operator.* The operators $`(J_0 L_{M x}) \oplus B x`
depend continuously, in operator norm, on {lean}`x` where the loops {lean}`M x` and the operators
{lean}`B x` do. -/
theorem continuousOn_prodMap_loopOperator {X : Type*} [TopologicalSpace X]
    {M : X → C(AddCircle T, F →L[ℝ] F)} {B : X → E →L[ℝ] E'} {s : Set X}
    (hM : ContinuousOn M s) (hB : ContinuousOn B s) :
    ContinuousOn (fun x ↦ (I • loopOperator T (M x)).prodMap (B x)) s :=
  ContinuousOn.prod_mapL ℝ (((continuous_loopOperator T).const_smul I).comp_continuousOn hM) hB

/-- *The asymptotic operator beside an invertible operator has index zero*: the index is additive
under {name}`ContinuousLinearMap.prodMap`, $`J_0 L_S` has the index zero of $`L_S`, and the
invertible {lean}`B` has index zero. -/
@[simp]
theorem index_prodMap_loopOperator (hB : B.IsInvertible) :
    ((I • loopOperator T S).prodMap B).index = 0 := by
  have hL := isFredholm_I_smul_loopOperator T S
  have := hL.finite_ker
  have := hL.finite_coker
  have := hB.isFredholm.finite_ker
  have := hB.isFredholm.finite_coker
  rw [ContinuousLinearMap.index_prodMap, B.index_eq_zero_of_bijective hB.bijective, add_zero,
    index_I_smul_loopOperator]

/-- For an invertible {lean}`B`, $`(J_0 L_S) \oplus B` is injective exactly when $`L_S` is. -/
theorem injective_prodMap_loopOperator_iff (hB : B.IsInvertible) :
    Function.Injective ((I • loopOperator T S).prodMap B) ↔
      Function.Injective (loopOperator T S) := by
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_injective, and_iff_left hB.injective,
    ← smulIEquiv_comp, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  exact (ContinuousLinearEquiv.injective _).of_comp_iff _

/-- *The Fredholm alternative for the asymptotic operator beside an invertible operator.* For an
invertible {lean}`B`, $`(J_0 L_S) \oplus B` is invertible exactly when $`\det (1 - \Psi(T)) \ne 0`,
where $`\Psi` is {name}`TauCeti.dysonSeriesLeft` of $`S`. -/
theorem isInvertible_prodMap_loopOperator_iff_det_ne_zero (hB : B.IsInvertible) :
    ((I • loopOperator T S).prodMap B).IsInvertible ↔
      LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)) ≠ 0 := by
  rw [ContinuousLinearMap.isInvertible_prodMap_iff, and_iff_left hB,
    ContinuousLinearMap.isInvertible_I_smul_iff, isInvertible_loopOperator_iff_det_ne_zero]

/-- *The determinant line of a nondegenerate asymptotic operator beside an invertible operator.* Let
$`(J_0 L_S) \oplus B` be bijective, equivalently $`\det (1 - \Psi(T)) \ne 0`. Transporting its
determinant line to that of $`1 - \Psi(T)` ({name}`TauCeti.detLineProdMapLoopOperatorEquiv`) and
applying the canonical trivialization of the determinant line of an endomorphism
({name}`LinearMap.detLineEndEquiv`) gives $`(\det (1 - \Psi(T)))^{-1}` times the trivialization of
the determinant line of the bijective operator ({name}`LinearMap.detLineEquivOfBijective`). -/
theorem detLineEndEquiv_detLineProdMapLoopOperatorEquiv (hB : B.IsInvertible)
    (hD : Function.Bijective ((I • loopOperator T S).prodMap B).toLinearMap)
    (x : ((I • loopOperator T S).prodMap B).toLinearMap.detLine) :
    LinearMap.detLineEndEquiv (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))
        (detLineProdMapLoopOperatorEquiv T S hB x) =
      (LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)))⁻¹ *
        ((I • loopOperator T S).prodMap B).toLinearMap.detLineEquivOfBijective hD x := by
  have hinj := (injective_loopOperator_iff T S).1
    ((injective_prodMap_loopOperator_iff T S hB).1 hD.1)
  have hP := And.intro hinj (LinearMap.injective_iff_surjective.1 hinj)
  -- The two steps are composed as terms: `rw` times out on the large operator types here.
  refine (LinearMap.detLineEndEquiv_eq_inv_det_mul _ hP _).trans ?_
  exact congrArg (_ * ·) (LinearMap.detLineEquivOfBijective_detLineCongrKerCoker hD hP _ _ x)

/-- *The orientation sign of a nondegenerate asymptotic operator beside an invertible operator.* In
the situation of {name}`TauCeti.detLineEndEquiv_detLineProdMapLoopOperatorEquiv`, the orientation of
the determinant line of $`(J_0 L_S) \oplus B` induced by the canonical trivialization for
$`1 - \Psi(T)` and the orientation given by bijectivity differ by the sign of $`\det (1 - \Psi(T))`.
-/
theorem sign_detLineEndEquiv_detLineProdMapLoopOperatorEquiv (hB : B.IsInvertible)
    (hD : Function.Bijective ((I • loopOperator T S).prodMap B).toLinearMap)
    (x : ((I • loopOperator T S).prodMap B).toLinearMap.detLine) :
    SignType.sign (LinearMap.detLineEndEquiv
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))
          (detLineProdMapLoopOperatorEquiv T S hB x)) =
      SignType.sign (LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))) *
        SignType.sign
          (((I • loopOperator T S).prodMap B).toLinearMap.detLineEquivOfBijective hD x) := by
  have h (a b : ℝ) : SignType.sign (a⁻¹ * b) = SignType.sign a * SignType.sign b := by
    rw [sign_mul, TauCeti.sign_inv]
  exact (congrArg SignType.sign
    (detLineEndEquiv_detLineProdMapLoopOperatorEquiv T S hB hD x)).trans (h _ _)

end ProdMap

section Operator

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as the Sobolev spaces below need. -/
local instance instCompleteSpacePeriodicTorusOperator : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- The orbit-torus operator $`\partial s + A` on maps periodic of period {lean}`ℓ` in $`s`, for the
asymptotic operator $`A \zeta = J_0 (\zeta' - S \zeta)` of a loop {lean}`S`. A map periodic in $`s`
is a pair $`(a_0, x)` of its $`s`-independent mode $`a_0 \in H^1(F)` and its modes of frequencies
$`2(k + 1)\pi/\mathcal{l}` ({name}`TauCeti.torusModeSobolev`); the operator is $`A` on the first and
{name}`TauCeti.torusModeOperator` on the second. -/
def periodicTorusOperator (ℓ : ℝ) (S : C(AddCircle T, F →L[ℝ] F)) :
    CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →L[ℝ]
      CircleSobolev 0 F × 𝕐[F] :=
  (I • loopOperator T S).prodMap (torusModeOperator T _ S)

@[simp]
theorem periodicTorusOperator_apply (ℓ : ℝ) (S : C(AddCircle T, F →L[ℝ] F))
    (x : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ)) :
    periodicTorusOperator T ℓ S x = (I • loopOperator T S x.1, torusModeOperator T _ S x.2) :=
  (rfl)

/-- {name}`TauCeti.periodicTorusOperator` is $`(J_0 L_S) \oplus B` for the operator $`B` on the
modes of nonzero frequency. -/
theorem periodicTorusOperator_eq_prodMap (ℓ : ℝ) (S : C(AddCircle T, F →L[ℝ] F)) :
    periodicTorusOperator T ℓ S =
      (I • loopOperator T S).prodMap (torusModeOperator T (periodicModeFrequency ℓ) S) :=
  (rfl)

/-- *Complex linearity.* If the loop operator $`L_S` commutes with multiplication by complex
scalars, as for a constant complex scalar loop, so does the operator $`\partial s + A` on maps
periodic in $`s`, the complex structure of the Sobolev spaces acting by $`J_0`. -/
theorem periodicTorusOperator_apply_smul (ℓ : ℝ) {S : C(AddCircle T, F →L[ℝ] F)}
    (hS : ∀ (c : ℂ) (a : CircleSobolev 1 F), loopOperator T S (c • a) = c • loopOperator T S a)
    (c : ℂ) (x : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ)) :
    periodicTorusOperator T ℓ S (c • x) = c • periodicTorusOperator T ℓ S x := by
  refine Prod.ext ?_ (torusModeOperator_apply_smul T _ hS c x.2)
  simp [hS, smul_comm c I]

/-- *The reference operator is complex linear.* For $`S = 0` the operator
$`\partial s + J_0 \partial t` on maps periodic in $`s` commutes with multiplication by complex
scalars, the complex structure of the Sobolev spaces acting by $`J_0`. -/
theorem periodicTorusOperator_zero_apply_smul (ℓ : ℝ) (c : ℂ)
    (x : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ)) :
    periodicTorusOperator T ℓ 0 (c • x) = c • periodicTorusOperator T ℓ 0 x :=
  periodicTorusOperator_apply_smul T ℓ (fun c a ↦ by simp) c x

/-- *Continuous dependence on the loop.* The operator $`\partial s + A` on maps periodic in $`s`
depends continuously, in operator norm, on the loop $`S` with its uniform norm. -/
theorem continuous_periodicTorusOperator (ℓ : ℝ) :
    Continuous (periodicTorusOperator (F := F) T ℓ) :=
  ((continuous_loopOperator T).const_smul I).prod_mapL ℝ (continuous_torusModeOperator T _)

end Operator

section Inner

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {ℓ : ℝ}

/-- A finite-dimensional complex space is complete, as the Sobolev spaces below need. -/
local instance instCompleteSpacePeriodicSobolev : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- *The kernel of the periodic orbit-torus operator.* For $`\mathcal{l} \ne 0` and an
infinitesimally symplectic loop {lean}`S`, taking the $`s`-independent mode is a linear equivalence
from the kernel of $`\partial s + A` on maps periodic in $`s`
({name}`TauCeti.periodicTorusOperator`) onto the kernel of $`L_S \zeta = \zeta' - S \zeta`
({forward}`TauCeti.coe_kerPeriodicTorusOperatorEquiv_apply`); the kernel elements are
$`s`-independent. It is {name}`TauCeti.kerProdMapLoopOperatorEquiv` for the invertible operator on
the other modes. -/
def kerPeriodicTorusOperatorEquiv (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    ker (periodicTorusOperator T ℓ S).toLinearMap ≃ₗ[ℝ]
      ker (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F) :=
  kerProdMapLoopOperatorEquiv T S (isInvertible_torusModeOperator_periodic T hℓ S hS)

/-- The kernel elements of {name}`TauCeti.periodicTorusOperator` are $`s`-independent: the inverse
of {name}`TauCeti.kerPeriodicTorusOperatorEquiv` sends {lean}`a` to the map $`(a, 0)` with no other
modes. -/
@[simp]
theorem kerPeriodicTorusOperatorEquiv_symm_apply (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (a : ker (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F)) :
    ((kerPeriodicTorusOperatorEquiv T hℓ S hS).symm a :
      CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ)) =
        ((a : CircleSobolev 1 F), 0) :=
  kerProdMapLoopOperatorEquiv_symm_apply T S _ a

@[simp]
theorem coe_kerPeriodicTorusOperatorEquiv_apply (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (x : ker (periodicTorusOperator T ℓ S).toLinearMap) :
    (kerPeriodicTorusOperatorEquiv T hℓ S hS x : CircleSobolev 1 F) = x.val.1 :=
  coe_kerProdMapLoopOperatorEquiv_apply T S _ x

/-- *The cokernel of the periodic orbit-torus operator.* For $`\mathcal{l} \ne 0` and an
infinitesimally symplectic loop {lean}`S`, $`z \mapsto -J_0 z_0` on the $`s`-independent mode
induces a linear equivalence from the cokernel of $`\partial s + A` on maps periodic in $`s`
({name}`TauCeti.periodicTorusOperator`) onto the cokernel of $`L_S \zeta = \zeta' - S \zeta`
({forward}`TauCeti.quotientRangePeriodicTorusOperatorEquiv_mk`). It is
{name}`TauCeti.quotientRangeProdMapLoopOperatorEquiv` for the invertible operator on the other
modes. -/
def quotientRangePeriodicTorusOperatorEquiv (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    ((CircleSobolev 0 F × 𝕐[F]) ⧸ range (periodicTorusOperator T ℓ S).toLinearMap) ≃ₗ[ℝ]
      CircleSobolev 0 F ⧸ range (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F) :=
  quotientRangeProdMapLoopOperatorEquiv T S (isInvertible_torusModeOperator_periodic T hℓ S hS)

/-- On the class of {lean}`z`, {name}`TauCeti.quotientRangePeriodicTorusOperatorEquiv` is the class
of $`-J_0 z_0`, where $`z_0` is the $`s`-independent mode of {lean}`z`. -/
@[simp]
theorem quotientRangePeriodicTorusOperatorEquiv_mk (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (z : CircleSobolev 0 F × 𝕐[F]) :
    quotientRangePeriodicTorusOperatorEquiv T hℓ S hS (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((-I) • z.1) :=
  quotientRangeProdMapLoopOperatorEquiv_mk T S _ z

/-- *The determinant line of the periodic orbit-torus operator.* For $`\mathcal{l} \ne 0` and an
infinitesimally symplectic loop {lean}`S`, the isomorphisms of kernels and cokernels with those of
$`L_S \zeta = \zeta' - S \zeta` ({name}`TauCeti.kerPeriodicTorusOperatorEquiv`,
{name}`TauCeti.quotientRangePeriodicTorusOperatorEquiv`), followed by those of $`L_S` with
$`1 - \Psi(T)` ({name}`TauCeti.CircleSobolev.kerLoopOperatorEquiv`,
{name}`TauCeti.CircleSobolev.quotientRangeLoopOperatorEquiv`), identify the determinant line of
$`\partial s + A` on maps periodic in $`s` with the determinant line of $`1 - \Psi(T)`, where
$`\Psi` is {name}`TauCeti.dysonSeriesLeft` of $`S`. -/
def detLinePeriodicTorusOperatorEquiv (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (periodicTorusOperator T ℓ S).toLinearMap.detLine ≃ₗ[ℝ]
      (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)).detLine :=
  detLineProdMapLoopOperatorEquiv T S (isInvertible_torusModeOperator_periodic T hℓ S hS)

/-- {name}`TauCeti.detLinePeriodicTorusOperatorEquiv` is the isomorphism of determinant lines
induced by the isomorphisms of kernels and cokernels with those of $`1 - \Psi(T)`. -/
theorem detLinePeriodicTorusOperatorEquiv_def (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    detLinePeriodicTorusOperatorEquiv T hℓ S hS =
      LinearMap.detLineCongrKerCoker
        ((kerPeriodicTorusOperatorEquiv T hℓ S hS).trans (kerLoopOperatorEquiv T S))
        ((quotientRangePeriodicTorusOperatorEquiv T hℓ S hS).trans
          (quotientRangeLoopOperatorEquiv T S)) :=
  (rfl)

/-- {name}`TauCeti.detLinePeriodicTorusOperatorEquiv` is the transport along the isomorphisms of
kernels and cokernels with those of $`L_S` ({name}`TauCeti.kerPeriodicTorusOperatorEquiv`,
{name}`TauCeti.quotientRangePeriodicTorusOperatorEquiv`), followed by the identification of the
determinant line of $`L_S` with that of $`1 - \Psi(T)`
({name}`TauCeti.CircleSobolev.detLineLoopOperatorEquiv`). -/
theorem detLinePeriodicTorusOperatorEquiv_eq_trans (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    detLinePeriodicTorusOperatorEquiv T hℓ S hS =
      (LinearMap.detLineCongrKerCoker (kerPeriodicTorusOperatorEquiv T hℓ S hS)
        (quotientRangePeriodicTorusOperatorEquiv T hℓ S hS)).trans
        (detLineLoopOperatorEquiv T S) :=
  detLineProdMapLoopOperatorEquiv_eq_trans T S _

/-- *The periodic orbit-torus operator is Fredholm.* It is the direct sum of the Fredholm
operator $`J_0 L_S` and an invertible operator. -/
theorem isFredholm_periodicTorusOperator (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (periodicTorusOperator T ℓ S).IsFredholm :=
  isFredholm_prodMap_loopOperator T S (isInvertible_torusModeOperator_periodic T hℓ S hS)

/-- *The periodic orbit-torus operator has index zero*, as $`L_S`, whose kernel and cokernel it
shares. -/
@[simp]
theorem index_periodicTorusOperator (hℓ : ℓ ≠ 0) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (periodicTorusOperator T ℓ S).index = 0 :=
  index_prodMap_loopOperator T S (isInvertible_torusModeOperator_periodic T hℓ S hS)

/-- *The Fredholm alternative for the periodic orbit-torus operator.* For $`\mathcal{l} \ne 0` and
an infinitesimally symplectic loop {lean}`S`, the operator $`\partial s + A` on maps periodic in
$`s` is invertible exactly when $`\det (1 - \Psi(T)) \ne 0`, where $`\Psi` is
{name}`TauCeti.dysonSeriesLeft` of $`S`. In the geometric application, the untwisted normal operator
of an orbit torus is invertible exactly when the linearized return map of the orbit does not have
$`1` as an eigenvalue. -/
theorem isInvertible_periodicTorusOperator_iff_det_ne_zero (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (periodicTorusOperator T ℓ S).IsInvertible ↔
      LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)) ≠ 0 :=
  isInvertible_prodMap_loopOperator_iff_det_ne_zero T S
    (isInvertible_torusModeOperator_periodic T hℓ S hS)

/-- *The determinant line of a nondegenerate periodic orbit-torus operator.* Let $`\partial s + A`
on maps periodic in $`s` be bijective, equivalently $`\det (1 - \Psi(T)) \ne 0`. Transporting its
determinant line to that of $`1 - \Psi(T)` ({name}`TauCeti.detLinePeriodicTorusOperatorEquiv`) and
applying the canonical trivialization of the determinant line of an endomorphism
({name}`LinearMap.detLineEndEquiv`) gives $`(\det (1 - \Psi(T)))^{-1}` times the trivialization of
the determinant line of the bijective operator ({name}`LinearMap.detLineEquivOfBijective`). -/
theorem detLineEndEquiv_detLinePeriodicTorusOperatorEquiv (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hD : Function.Bijective (periodicTorusOperator T ℓ S).toLinearMap)
    (x : (periodicTorusOperator T ℓ S).toLinearMap.detLine) :
    LinearMap.detLineEndEquiv (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))
        (detLinePeriodicTorusOperatorEquiv T hℓ S hS x) =
      (LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)))⁻¹ *
        (periodicTorusOperator T ℓ S).toLinearMap.detLineEquivOfBijective hD x :=
  detLineEndEquiv_detLineProdMapLoopOperatorEquiv T S _ hD x

/-- *The orientation sign of a nondegenerate periodic orbit-torus operator.* In the situation of
{name}`TauCeti.detLineEndEquiv_detLinePeriodicTorusOperatorEquiv`, the orientation of the
determinant line of $`\partial s + A` on maps periodic in $`s` induced by the canonical
trivialization for $`1 - \Psi(T)` and the orientation given by bijectivity differ by the sign of
$`\det (1 - \Psi(T))`. -/
theorem sign_detLineEndEquiv_detLinePeriodicTorusOperatorEquiv (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hD : Function.Bijective (periodicTorusOperator T ℓ S).toLinearMap)
    (x : (periodicTorusOperator T ℓ S).toLinearMap.detLine) :
    SignType.sign (LinearMap.detLineEndEquiv
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))
          (detLinePeriodicTorusOperatorEquiv T hℓ S hS x)) =
      SignType.sign (LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F))) *
        SignType.sign
          ((periodicTorusOperator T ℓ S).toLinearMap.detLineEquivOfBijective hD x) :=
  sign_detLineEndEquiv_detLineProdMapLoopOperatorEquiv T S _ hD x

end Inner

end TauCeti
