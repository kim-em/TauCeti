/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.RepresentationTheory.Smooth.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integrated action of the Hecke algebra on a smooth representation

Let $`G` be a Hausdorff topological group, $`A` a commutative semiring, $`\mu` an $`A`-valued Haar
measure on $`G` and $`\rho` a smooth representation of $`G` on an $`A`-module $`V`. For a vector
$`v`, the orbit map $`g \mapsto \rho g v` is locally constant, since the stabilizer of $`v` is open;
so for a test function $`f \in C_c^{\infty}(G, A)` the function $`g \mapsto f(g) \cdot \rho(g) v` is
locally constant with compact support, and its integral is the *integrated action*

$`f \cdot v = \int f(g) \rho(g) v \, d\mu(g)`

({forward}`TauCeti.HaarMeasureWithValues.integratedAction`). It is $`A`-bilinear, it is linear in
$`\mu` ({forward}`TauCeti.HaarMeasureWithValues.integratedAction_add_measure` and
{forward}`TauCeti.HaarMeasureWithValues.integratedAction_smul_measure`), and it turns convolution
into composition, $`(f_1 \star f_2) \cdot v = f_1 \cdot (f_2 \cdot v)`
({forward}`TauCeti.HaarMeasureWithValues.integratedAction_convolution`): both sides are the integral
over $`G \times G` of $`(x, y) \mapsto f_1(y) f_2(y^{-1}x) \rho(x) v`, by Fubini's theorem and the
left invariance of $`\mu`. So $`V` is a module over the Hecke algebra $`H(G, A)`
({forward}`TauCeti.HaarMeasureWithValues.integratedActionHom`, a non-unital algebra map to
$`\operatorname{End}_A(V)`). Left translation of the test function is the action of $`G`,
$`(\lambda_g f) \cdot v = \rho(g) (f \cdot v)`, and a test function invariant under left translation
by $`U` lands in $`V^U`, the vectors whose stabilizer contains $`U`. The indicator of a compact open
set $`K` acts by $`\mu(K)` on the vectors fixed by $`K`; in particular that of a compact open
subgroup $`U` acts on $`V^U` by $`\mu(U)`.

## Main definitions

* {name}`Representation.orbitIntegrand` applied to $`ρ`, $`f` and $`v`: the test function
  $`g \mapsto f(g) \cdot \rho(g) v`, bilinear in $`f` and $`v`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction` applied to $`μ` and $`ρ`:
  $`f \cdot v = \int f(g) \rho(g) v \, d\mu(g)`, an $`A`-bilinear map
  $`C_c^{\infty}(G, A) \to V \to V`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedActionHom` applied to $`μ` and $`ρ`: the same as
  a non-unital $`A`-algebra map from $`H(G, A)` to $`\operatorname{End}_A(V)`.

## Main results

* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_trivial`: on a trivial representation,
  $`f \cdot v = \left(\int f \, d\mu\right) \bullet v`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_convolution`:
  $`(f_1 \star f_2) \cdot v = f_1 \cdot (f_2 \cdot v)`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_regular`: the integrated action on the
  translation representation of the test functions is left convolution.
* {forward}`TauCeti.HaarMeasureWithValues.map_integratedAction`: intertwining maps commute with the
  integrated action.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_compactlySupportedRep`:
  $`(\lambda_g f) \cdot v = \rho(g) (f \cdot v)`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_rightTranslation_conjAct`: conjugating
  the test function and right translating the Haar measure by $`g` conjugates the operator
  $`f \cdot -` by $`\rho(g)`.
* {forward}`TauCeti.HaarMeasureWithValues.le_stabilizer_integratedAction`: if $`f` is invariant
  under left translation by a subgroup $`U`, then $`U` fixes $`f \cdot v`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_mem_invariants`: the same, stated as
  membership of $`f \cdot v` in the $`U`-invariants $`V^U`.
* {forward}`TauCeti.HaarMeasureWithValues.integratedAction_compactOpenIndicator`:
  $`(1_K \cdot a) \cdot v = \mu(K) \cdot a \cdot v` for $`K` compact open and $`v` fixed by $`K`.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

open Set Function TopologicalSpace LocallyConstant Representation

namespace Representation

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V] [ContinuousConstSMul G G] (ρ : Representation A G V) [ρ.IsSmooth]

/-- The test function $`g \mapsto f(g) \cdot \rho(g) v` on {lean}`G`, whose integral is the
integrated action $`f \cdot v`, as an {lean}`A`-bilinear map in $`f` and $`v`. -/
def orbitIntegrand : compactlySupported A G A →ₗ[A] V →ₗ[A] compactlySupported A G V :=
  LinearMap.mk₂ A (fun f v => compactlySupported.smulLocallyConstant f (ρ.orbitLocallyConstant v))
    (fun _ _ _ => by ext; simp [add_smul])
    (fun _ _ _ => by ext; simp [mul_smul])
    (fun _ _ _ => by ext; simp)
    (fun c _ _ => by ext; simp [smul_comm c])

@[simp]
theorem orbitIntegrand_apply (f : compactlySupported A G A) (v : V) (g : G) :
    (ρ.orbitIntegrand f v : LocallyConstant G V) g = (f : LocallyConstant G A) g • ρ g v := by
  rw [orbitIntegrand, LinearMap.mk₂_apply, compactlySupported.smulLocallyConstant_apply,
    orbitLocallyConstant_apply]

end Representation

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V]

section Action

variable [ContinuousConstSMul G G] (μ : HaarMeasureWithValues A G) (ρ : Representation A G V)
  [ρ.IsSmooth]

/-- The *integrated action* of test functions on a smooth representation,
$`f \cdot v = \int f(g) \rho(g) v \, d\mu(g)`, an {lean}`A`-bilinear map. -/
noncomputable def integratedAction : compactlySupported A G A →ₗ[A] V →ₗ[A] V :=
  ρ.orbitIntegrand.compr₂ μ.integral

/-- $`f \cdot v` is the integral of $`g \mapsto f(g) \cdot \rho(g) v`. -/
theorem integratedAction_apply (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ f v = μ.integral (ρ.orbitIntegrand f v) :=
  (rfl)

/-- On a trivial representation, $`f \cdot v = \left(\int f \, d\mu\right) \bullet v`. -/
@[simp]
theorem integratedAction_trivial (f : compactlySupported A G A) (v : V) :
    integratedAction μ (trivial A G V) f v = μ.integral f • v := by
  have h := μ.integral_comp_comm (LinearMap.smulRight (LinearMap.id : A →ₗ[A] A) v) f
  rw [LinearMap.smulRight_apply, LinearMap.id_apply] at h
  rw [integratedAction_apply, ← h]
  congr 1
  ext g
  simp

/-- The integrated action is additive in the Haar measure. -/
@[simp]
theorem integratedAction_add_measure (ν : HaarMeasureWithValues A G)
    (f : compactlySupported A G A) (v : V) :
    integratedAction (μ + ν) ρ f v = integratedAction μ ρ f v + integratedAction ν ρ f v := by
  rw [integratedAction_apply, integratedAction_apply, integratedAction_apply,
    toCompactOpensAddContent_add, CompactOpensAddContent.integral_add_measure]

/-- The integrated action is homogeneous in the Haar measure. -/
@[simp]
theorem integratedAction_smul_measure (c : A) (f : compactlySupported A G A) (v : V) :
    integratedAction (c • μ) ρ f v = c • integratedAction μ ρ f v := by
  rw [integratedAction_apply, integratedAction_apply, toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure]

/-- Intertwining maps commute with the integrated action. -/
theorem map_integratedAction {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ)
    (f : compactlySupported A G A) (v : V) :
    φ (integratedAction μ ρ f v) = integratedAction μ σ f (φ v) := by
  rw [integratedAction_apply, integratedAction_apply, ← IntertwiningMap.toLinearMap_apply,
    ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext g
  simp only [compactlySupported.map_apply, orbitIntegrand_apply, map_smul,
    IntertwiningMap.toLinearMap_apply, φ.isIntertwining]

variable [T2Space G]

/-- *Left translation is the action of {lean}`G`.* $`(\lambda_g f) \cdot v = \rho(g) (f \cdot v)`,
where $`(\lambda_g f)(x) = f(g^{-1} x)`. -/
theorem integratedAction_compactlySupportedRep (g : G) (f : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (compactlySupportedRep A G G A g f) v =
      ρ g (integratedAction μ ρ f v) := by
  rw [integratedAction_apply, integratedAction_apply, ← CompactOpensAddContent.integral_comp_comm,
    ← integral_compactlySupportedRep μ g (compactlySupported.map (ρ g) (ρ.orbitIntegrand f v))]
  congr 1
  ext x
  simp only [orbitIntegrand_apply, compactlySupportedRep_apply_coe, compactlySupported.map_apply,
    map_smul, smul_eq_mul]
  rw [← mul_apply_eq_comp (ρ g) (ρ (g⁻¹ * x)) v, ← map_mul, mul_inv_cancel_left]

/-- If {lean}`f` is invariant under left translation by a subgroup {lean}`U`, then $`f \cdot v` is
fixed by {lean}`U`. -/
theorem le_stabilizer_integratedAction {U : Subgroup G} {f : compactlySupported A G A}
    (hf : ∀ u ∈ U, compactlySupportedRep A G G A u f = f) (v : V) :
    U ≤ ρ.stabilizer (integratedAction μ ρ f v) := fun u hu => by
  rw [mem_stabilizer, ← integratedAction_compactlySupportedRep, hf u hu]

/-- *An indicator acts on the vectors it fixes by its volume.* For {lean}`K` compact open and
{lean}`v` fixed by every point of {lean}`K`, $`(1_K \cdot a) \cdot v = \mu(K) \cdot a \cdot v`; for
instance $`1_U \cdot v = \mu(U) \cdot v` for $`U` a compact open subgroup and $`v \in V^U`. -/
theorem integratedAction_compactOpenIndicator (K : CompactOpens G) (a : A) {v : V}
    (hv : ∀ g ∈ K, ρ g v = v) :
    integratedAction μ ρ ⟨compactOpenIndicator K a, compactOpenIndicator_mem_compactlySupported K a⟩
      v = μ K • a • v := by
  classical
  rw [integratedAction_apply, ← μ.integral_compactOpenIndicator]
  congr 1
  ext g
  simp only [orbitIntegrand_apply, coe_compactOpenIndicator]
  by_cases hg : g ∈ K
  · simp [Set.indicator_of_mem (SetLike.mem_coe.2 hg), hv g hg]
  · simp [Set.indicator_of_notMem (mt SetLike.mem_coe.1 hg)]

end Action

variable [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
  (ρ : Representation A G V) [ρ.IsSmooth]

/-- Integrating left translations on the space of test functions gives left convolution. -/
theorem integratedAction_regular (f h : compactlySupported A G A) :
    integratedAction μ (compactlySupportedRep A G G A) f h = μ.convolution f h := by
  ext x
  let ev := (FunLike.evalLinearMap A (LocallyConstant G A) x).comp
    (compactlySupported A G A).subtype
  calc
    _ = ev (μ.integral ((compactlySupportedRep A G G A).orbitIntegrand f h)) := by
      rw [integratedAction_apply]
      simp only [ev, LinearMap.comp_apply, Submodule.subtype_apply, FunLike.evalLinearMap_apply]
    _ = _ := by
      rw [← CompactOpensAddContent.integral_comp_comm, convolution_apply]
      congr 1
      ext y
      simp [ev, orbitIntegrand_apply, convolutionKernel_apply, smul_eq_mul]

/-- *Conjugation and right translation.* For the conjugate test function
$`(g \cdot f)(x) = f(g^{-1} x g)` and the right translate $`(g \cdot \mu)(E) = \mu(E g)` of the Haar
measure, $`(g \cdot f) \cdot_{g \cdot \mu} v = \rho(g) (f \cdot_\mu \rho(g^{-1}) v)`. -/
theorem integratedAction_rightTranslation_conjAct (g : G) (f : compactlySupported A G A) (v : V) :
    integratedAction (rightTranslation A A G g μ) ρ
        (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) v =
      ρ g (integratedAction μ ρ f (ρ g⁻¹ v)) := by
  rw [← integratedAction_compactlySupportedRep, integratedAction_apply, integratedAction_apply,
    integral_rightTranslation]
  congr 1
  ext x
  simp [compactlySupportedRep_apply_coe, ConjAct.smul_def, MulOpposite.smul_eq_mul_unop, mul_assoc,
    ← mul_apply_eq_comp, ← map_mul]

/-- *Convolution acts by composition.* $`(f_1 \star f_2) \cdot v = f_1 \cdot (f_2 \cdot v)`. -/
theorem integratedAction_convolution (f₁ f₂ : compactlySupported A G A) (v : V) :
    integratedAction μ ρ (μ.convolution f₁ f₂) v =
      integratedAction μ ρ f₁ (integratedAction μ ρ f₂ v) := by
  -- Both sides are the integral over `G × G` of `(x, y) ↦ f₁(y) f₂(y⁻¹x) ρ(x) v`, integrated
  -- first in `y` on the left (Fubini) and first in `x` on the right, where the inner integral is
  -- computed by the left invariance of `μ`.
  let K : compactlySupported A (G × G) V :=
    compactlySupported.smulLocallyConstant (convolutionKernel f₁ f₂)
      ((ρ.orbitLocallyConstant v).comap (ContinuousMap.fst : C(G × G, G)))
  have hL : ρ.orbitIntegrand (μ.convolution f₁ f₂) v = integralRight V μ K := by
    ext x
    have h := μ.integral_comp_comm (LinearMap.smulRight (LinearMap.id : A →ₗ[A] A) (ρ x v))
      (compactlySupported.sliceRight A A x (convolutionKernel f₁ f₂))
    rw [LinearMap.smulRight_apply, LinearMap.id_apply] at h
    rw [integralRight_apply, orbitIntegrand_apply, convolution_apply, ← h]
    congr 1
    ext y
    simp [K]
  have hR : ρ.orbitIntegrand f₁ (integratedAction μ ρ f₂ v) = integralLeft V μ K := by
    ext y
    rw [integralLeft_apply, orbitIntegrand_apply, ← integratedAction_compactlySupportedRep,
      integratedAction_apply, ← map_smul]
    congr 1
    ext x
    simp [K, compactlySupportedRep_apply_coe, mul_smul]
  rw [integratedAction_apply, hL, integral_integralRight, integratedAction_apply μ ρ f₁, hR,
    integral_integralLeft]

/-- *Smooth representations are modules over the Hecke algebra.* The integrated action as a
non-unital {lean}`A`-algebra map from $`H(G, A)` to $`\operatorname{End}_A(V)`. -/
noncomputable def integratedActionHom : HeckeAlgebra μ →ₙₐ[A] Module.End A V where
  toFun f := integratedAction μ ρ f.toCompactlySupported
  map_smul' c f := by
    rw [HeckeAlgebra.toCompactlySupported_smul, map_smul, MonoidHom.id_apply]
  map_zero' := by
    rw [HeckeAlgebra.toCompactlySupported_zero, map_zero]
  map_add' f₁ f₂ := by
    rw [HeckeAlgebra.toCompactlySupported_add, map_add]
  map_mul' f₁ f₂ := LinearMap.ext fun v => by
    rw [HeckeAlgebra.toCompactlySupported_mul, integratedAction_convolution, mul_apply_eq_comp]

@[simp]
theorem integratedActionHom_apply (f : HeckeAlgebra μ) (v : V) :
    integratedActionHom μ ρ f v = integratedAction μ ρ f.toCompactlySupported v :=
  (rfl)

end HaarMeasureWithValues

/-! ### Invariant vectors -/

namespace HaarMeasureWithValues

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  [ContinuousConstSMul G G] [T2Space G] (μ : HaarMeasureWithValues A G) (ρ : Representation A G V)
  [ρ.IsSmooth]

/-- If a test function {lean}`f` is invariant under left translation by a subgroup {lean}`U`, then
$`f \cdot v = \int f(g) \rho(g) v \, d\mu(g)` lies in the {lean}`U`-invariants $`V^U`. -/
theorem integratedAction_mem_invariants {U : Subgroup G} {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp U.subtype)) (v : V) :
    integratedAction μ ρ f v ∈ invariants (ρ.comp U.subtype) := fun u ↦
  mem_stabilizer.1 (le_stabilizer_integratedAction μ ρ (fun u hu ↦ hf ⟨u, hu⟩) v u.property)

end HaarMeasureWithValues

end TauCeti
