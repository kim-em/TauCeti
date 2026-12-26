/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of the completed group algebra for continuous homomorphisms

Let $`R` be a compact commutative ring and $`\Gamma` a compact group. Every continuous homomorphism
$`\tau` from $`\Gamma` to $`A` into the multiplicative monoid of a compact, totally disconnected
topological $`R`-algebra $`A` extends uniquely to a continuous $`R`-algebra homomorphism

```
continuousLift hA τ hτ : R[[Γ]] →ₐ[R] A,   of R Γ γ ↦ τ γ.
```

This is the universal property of $`R[[\Gamma]]` as the completion of the group algebra $`R[\Gamma]`
(Ribes–Zalesskii, Section 5.3). It applies to targets on which $`\tau` does not factor through any
finite quotient of $`\Gamma`, such as $`R[[\Gamma]]` itself with
$`\tau \gamma = \kappa \gamma \cdot of R \Gamma \gamma` for a continuous character
$`\kappa : \Gamma \to R^x`. The levelwise universal property
{name}`TauCeti.completedGroupAlgebra.lift` does not reach these, since $`\tau` does not induce maps
on the levels $`R[\Gamma / U]`.

The construction lets $`\Gamma` act on $`A` by left multiplication through $`\tau`. This makes $`A`
a compact module with a continuous $`R`-linear action of $`\Gamma`, so the completed group algebra
acts on it ({name}`TauCeti.IsCompactModule.completedSMul`), and the lift sends $`x` to $`x \cdot 1`.
That the action of $`x` on $`a` is $`x \cdot 1` times $`a` follows from continuity: both sides are
continuous and $`R`-linear in $`x`, they agree on the group elements, and the group elements span a
dense submodule of $`R[[\Gamma]]` ({name}`TauCeti.completedGroupAlgebra.dense_span_range_of`). The
same density argument shows that continuous linear maps out of $`R[[\Gamma]]` are determined by
their values on the group elements
({name}`TauCeti.completedGroupAlgebra.linearMap_ext_of_continuous`), which gives uniqueness.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.continuousLift`: the continuous $`R`-algebra homomorphism
  from $`R[[\Gamma]]` to $`A` extending a continuous homomorphism $`\tau` from $`\Gamma` to $`A`.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.continuousLift_of`,
  {forward}`TauCeti.completedGroupAlgebra.continuous_continuousLift`,
  {forward}`TauCeti.completedGroupAlgebra.eq_continuousLift`: the lift extends $`\tau`, is
  continuous, and is the only continuous $`R`-algebra homomorphism extending $`\tau`.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 5.3.
-/

public section

namespace TauCeti

namespace completedGroupAlgebra

universe u v w

section LeftMulAction

variable (R : Type u) [CommRing R] {Γ : Type v} [Group Γ] {A : Type w} [Ring A] [Algebra R A]
  (τ : Γ →* A)

/-- The action of {lean}`Γ` on {lean}`A` by left multiplication through {lean}`τ`:
$`\gamma \cdot a = \tau(\gamma) \cdot a`. -/
private abbrev leftMulAction : DistribMulAction Γ A :=
  DistribMulAction.compHom A τ

/-- Under {lean}`leftMulAction τ`, the group element {lean}`γ` acts as left multiplication by
{lean}`τ γ`. -/
private theorem leftMulAction_smul (γ : Γ) (a : A) :
    letI := leftMulAction τ
    γ • a = τ γ * a :=
  (rfl)

/-- Left multiplication through {lean}`τ` commutes with the scalars of {lean}`R`. -/
private theorem smulCommClass_leftMulAction :
    letI := leftMulAction τ
    SMulCommClass Γ R A :=
  letI := leftMulAction τ
  ⟨fun γ r a ↦ mul_smul_comm r (τ γ) a⟩

/-- Left multiplication through a continuous {lean}`τ` is a continuous action. -/
private theorem continuousSMul_leftMulAction [TopologicalSpace Γ] [TopologicalSpace A]
    [ContinuousMul A] (hτ : Continuous τ) :
    letI := leftMulAction τ
    ContinuousSMul Γ A :=
  letI := leftMulAction τ
  ⟨(hτ.comp continuous_fst).mul continuous_snd⟩

end LeftMulAction

section ContinuousLift

variable {R : Type u} [CommRing R] [TopologicalSpace R] [CompactSpace R]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [SeparatelyContinuousMul Γ]
  {A : Type w} [Ring A] [Algebra R A] [TopologicalSpace A] [ContinuousMul A]
  (hA : IsCompactModule R A) (τ : Γ →* A) (hτ : Continuous τ)

include hA hτ in
/-- With {lean}`Γ` acting by left multiplication through {lean}`τ`, the action of $`x : R[[\Gamma]]`
on {lean}`a` is right multiplication of $`x \cdot 1` by {lean}`a`. Both sides are continuous and
{lean}`R`-linear in {lean}`x`, and they agree on the group elements. -/
private theorem completedSMul_eq_mul (x : completedGroupAlgebra R Γ) (a : A) :
    letI := leftMulAction τ
    haveI := smulCommClass_leftMulAction R τ
    haveI := continuousSMul_leftMulAction τ hτ
    hA.completedSMul x a = hA.completedSMul x 1 * a := by
  let _ : DistribMulAction Γ A := leftMulAction τ
  have := smulCommClass_leftMulAction R τ
  have := continuousSMul_leftMulAction τ hτ
  have := hA.t2Space
  have hcont (m : A) : Continuous fun x : completedGroupAlgebra R Γ ↦ hA.completedSMul x m :=
    hA.continuous_completedSMul.comp (continuous_id.prodMk continuous_const)
  let f : completedGroupAlgebra R Γ →ₗ[R] A :=
    { toFun x := hA.completedSMul x a
      map_add' x y := hA.add_completedSMul x y a
      map_smul' r x := hA.smul_completedSMul r x a }
  let g : completedGroupAlgebra R Γ →ₗ[R] A :=
    { toFun x := hA.completedSMul x 1 * a
      map_add' x y := by rw [hA.add_completedSMul, add_mul]
      map_smul' r x := by rw [hA.smul_completedSMul, smul_mul_assoc, RingHom.id_apply] }
  have hfg : f = g := linearMap_ext_of_continuous (hcont a) ((hcont 1).mul continuous_const)
    fun γ ↦ by
      simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, hA.completedSMul_of,
        leftMulAction_smul, mul_one]
  exact LinearMap.congr_fun hfg x

/-- *The continuous lift.* A continuous homomorphism {lean}`τ : Γ →* A` into the multiplicative
monoid of a compact, totally disconnected topological {lean}`R`-algebra extends to an
{lean}`R`-algebra homomorphism from $`R[[\Gamma]]` to $`A` sending each group element
$`of R \Gamma \gamma` to $`\tau \gamma` ({forward}`continuousLift_of`). It is continuous
({forward}`continuous_continuousLift`) and is the only continuous {lean}`R`-algebra homomorphism
extending {lean}`τ` ({forward}`eq_continuousLift`). -/
noncomputable def continuousLift : completedGroupAlgebra R Γ →ₐ[R] A :=
  letI := leftMulAction τ
  haveI := smulCommClass_leftMulAction R τ
  haveI := continuousSMul_leftMulAction τ hτ
  { toFun x := hA.completedSMul x 1
    map_one' := hA.one_completedSMul Γ 1
    map_mul' x y := by
      rw [hA.mul_completedSMul, completedSMul_eq_mul hA τ hτ x]
    map_zero' := hA.zero_completedSMul Γ 1
    map_add' x y := hA.add_completedSMul x y 1
    commutes' r := by
      rw [hA.completedSMul_algebraMap, Algebra.algebraMap_eq_smul_one] }

/-- The continuous lift, unfolded: {lean}`x` acts on $`1` through left multiplication by {lean}`τ`.
-/
private theorem continuousLift_apply (x : completedGroupAlgebra R Γ) :
    letI := leftMulAction τ
    haveI := smulCommClass_leftMulAction R τ
    haveI := continuousSMul_leftMulAction τ hτ
    continuousLift hA τ hτ x = hA.completedSMul x 1 :=
  (rfl)

/-- The continuous lift sends the group element {lean}`γ` to {lean}`τ γ`. -/
@[simp]
theorem continuousLift_of (γ : Γ) : continuousLift hA τ hτ (of R Γ γ) = τ γ := by
  let _ : DistribMulAction Γ A := leftMulAction τ
  have := smulCommClass_leftMulAction R τ
  have := continuousSMul_leftMulAction τ hτ
  rw [continuousLift_apply, hA.completedSMul_of, leftMulAction_smul, mul_one]

/-- The continuous lift is continuous. -/
theorem continuous_continuousLift : Continuous (continuousLift hA τ hτ) := by
  let _ : DistribMulAction Γ A := leftMulAction τ
  have := smulCommClass_leftMulAction R τ
  have := continuousSMul_leftMulAction τ hτ
  rw [funext (continuousLift_apply hA τ hτ)]
  exact hA.continuous_completedSMul.comp (continuous_id.prodMk continuous_const)

/-- *Uniqueness of the continuous lift.* A continuous {lean}`R`-algebra homomorphism
$`R[[\Gamma]] \to A` sending every group element $`of R \Gamma \gamma` to $`\tau \gamma` is the
continuous lift of {lean}`τ`. -/
theorem eq_continuousLift {φ : completedGroupAlgebra R Γ →ₐ[R] A} (hφ : Continuous φ)
    (h : ∀ γ : Γ, φ (of R Γ γ) = τ γ) : φ = continuousLift hA τ hτ :=
  have := hA.t2Space
  algHom_ext_of_continuous hφ (continuous_continuousLift hA τ hτ) fun γ ↦ by
    rw [h, continuousLift_of]

end ContinuousLift

end completedGroupAlgebra

end TauCeti
