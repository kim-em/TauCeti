/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Inversion
public import TauCeti.NumberTheory.HeckeRing.Representation
import TauCeti.NumberTheory.HeckeRing.LinearExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of a Hecke ring on invariant vectors

Let $`(H, \Delta)` be a Hecke pair in a group $`G` ({name}`IsHeckeTriple` Δ H H), $`R` a commutative
ring and $`\rho` a representation of $`G` on an $`R`-module $`V`. Each double coset $`D = H g H`,
$`g \in \Delta`, is a finite union $`\bigsqcup_i b_i H` of left cosets and acts on the
$`H`-invariants of $`V` by $`v \mapsto \sum_i \rho(b_i) v` ({name}`HeckeCoset.invariantsHecke`).
Extending linearly gives the action of the Hecke ring $`\mathbb{T} \Delta H R`, the $`R`-linear
combinations of double cosets with the convolution product, on the $`H`-invariants: $`f` acts by
$`v \mapsto \sum_{g H} f(g) \rho(g) v`. It is an $`R`-algebra homomorphism
$`\mathbb{T} \Delta H R \to_{R\text{-alg}} \operatorname{End}_R(V^H)`
({forward}`HeckeCosetModule.invariantsAction`): the identity double coset $`H` acts as the identity
({name}`HeckeCoset.invariantsHecke_one`), and a product of double cosets acts as the composition of
their actions ({name}`HeckeCoset.invariantsHecke_comp`).

In the opposite convention a double coset $`D = \Gamma_1 g \Gamma_2 = \bigsqcup_i \Gamma_1 a_i` acts
through its decomposition into right cosets, by $`v \mapsto \sum_i \rho(a_i^{-1}) v`, from
$`\Gamma_1`-invariants to $`\Gamma_2`-invariants ({name}`HeckeCoset.invariantsHeckeOpposite`, in
{module}`TauCeti.NumberTheory.HeckeRing.Representation`). This is the action of the inverted double
coset $`D^{-1} = \Gamma_2 g^{-1} \Gamma_1` of the inverse submonoid $`\Delta^{-1}`
({name}`HeckeCoset.invEquiv`); by the anti-isomorphism of
{module}`TauCeti.NumberTheory.HeckeRing.Inversion` it reverses composition
({forward}`HeckeCoset.invariantsHeckeOpposite_comp`). Composing the action of
$`\mathbb{T} \Delta^{-1} H R` with the anti-isomorphism {name}`HeckeCosetModule.invAlgEquiv` makes
the $`H`-invariants a module over the opposite ring $`(\mathbb{T} \Delta H R)^{mop}`
({forward}`HeckeCosetModule.invariantsActionOpposite`).

## Main definitions

* {forward}`HeckeCosetModule.invariantsActionLinearMap`: the linear extension of the actions of the
  double cosets on the $`H`-invariants of $`\rho`.
* {forward}`HeckeCosetModule.invariantsAction`: the same map as an $`R`-algebra homomorphism.
* {forward}`HeckeCosetModule.invariantsActionOpposite`: the action of the opposite Hecke ring
  $`(\mathbb{T} \Delta H R)^{mop}` on the $`H`-invariants.

## Main results

* {forward}`HeckeCosetModule.invariantsAction_single`: a multiple $`c [D]` of a double coset acts as
  $`c` times the action of $`D`.
* {forward}`HeckeCosetModule.coe_invariantsAction_apply`: $`f` acts by
  $`v \mapsto \sum_{gH} f(g) \rho(g) v`, the Hecke operator ({name}`Representation.heckeOperator`)
  of $`f` viewed as a function on $`G`.
* {forward}`HeckeCosetModule.coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem`: the action
  of a double coset $`D = \bigsqcup_i b_i H` on an invariant vector $`v` is $`\sum_i \rho(b_i) v`;
  {forward}`HeckeCosetModule.coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem`: the same
  for the double coset of a given element $`g \in \Delta`, with $`H g H = \bigsqcup_i b_i H`.
* {forward}`HeckeCoset.invariantsHeckeOpposite_comp`: the opposite actions compose in the reverse
  order, with the multiplicities of {name}`HeckeCosetModule.mul`.
* {forward}`HeckeCosetModule.invariantsActionOpposite_op_single`: $`\operatorname{op}(c [D])` acts
  as $`c` times the opposite action of $`D`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §§3.1, 3.4.
-/

public section

open DoubleCoset Representation

open scoped HeckeCosetModule Pointwise

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V] {Δ : Submonoid G}
  {H : Subgroup G} (ρ : Representation R G V)

namespace HeckeCosetModule

/-- The {lean}`R`-linear map $`\mathbb{T} \Delta H R \to \operatorname{End}(V^H)` sending
$`\sum_D c_D [D]` to $`\sum_D c_D [D]`, where a double coset $`D = \bigsqcup_i b_i H` acts on the
{lean}`H`-invariants by $`v \mapsto \sum_i \rho(b_i) v`. It is multiplicative, see
{forward}`HeckeCosetModule.invariantsAction`. -/
noncomputable def invariantsActionLinearMap :
    𝕋 Δ H R →ₗ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  Finsupp.linearCombination R fun D ↦ D.invariantsHecke ρ

/-- {name}`HeckeCosetModule.invariantsActionLinearMap` is the sum of the actions of the double
cosets, weighted by the coefficients. -/
theorem invariantsActionLinearMap_apply (f : 𝕋 Δ H R) :
    invariantsActionLinearMap ρ f = f.sum fun D c ↦ c • D.invariantsHecke ρ :=
  Finsupp.linearCombination_apply R f

/-- A multiple $`c [D]` of a double coset acts as {lean}`c` times the action of {lean}`D`. -/
@[simp]
theorem invariantsActionLinearMap_single (D : HeckeCoset Δ H H) (c : R) :
    invariantsActionLinearMap ρ (single R D c) = c • D.invariantsHecke ρ :=
  sum_single_index R (zero_smul R _)

variable [IsHeckeTriple Δ H H]

/-- *The action of the Hecke ring on invariants.* For a Hecke pair $`(H, \Delta)` in {lean}`G` and a
representation {lean}`ρ` of {lean}`G` over a commutative ring {lean}`R`, the element
$`\sum_D c_D [D]` of {lean}`𝕋 Δ H R` acts on the {lean}`H`-invariants by $`\sum_D c_D [D]`, where a
double coset $`D = \bigsqcup_i b_i H` acts by $`v \mapsto \sum_i \rho(b_i) v`. This is an
{lean}`R`-algebra homomorphism. -/
noncomputable def invariantsAction :
    𝕋 Δ H R →ₐ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  AlgHom.ofLinearMap (invariantsActionLinearMap ρ)
    (by rw [one_def, invariantsActionLinearMap_single, one_smul, HeckeCoset.invariantsHecke_one])
    ((invariantsActionLinearMap ρ).map_mul_of_basis fun D₁ D₂ ↦ by
      rw [mul_def, invariantsActionLinearMap_single, invariantsActionLinearMap_single, one_smul,
        one_smul, Module.End.mul_eq_comp, HeckeCoset.invariantsHecke_comp,
        invariantsActionLinearMap_apply])

/-- {name}`HeckeCosetModule.invariantsAction` is {name}`HeckeCosetModule.invariantsActionLinearMap`.
-/
@[simp]
theorem toLinearMap_invariantsAction :
    (invariantsAction ρ).toLinearMap = invariantsActionLinearMap (Δ := Δ) (H := H) ρ :=
  AlgHom.toLinearMap_ofLinearMap _ _ _

/-- *The action of a multiple of a double coset*: $`c [D]` acts as {lean}`c` times the action of
{lean}`D`. -/
@[simp]
theorem invariantsAction_single (D : HeckeCoset Δ H H) (c : R) :
    invariantsAction ρ (single R D c) = c • D.invariantsHecke ρ :=
  invariantsActionLinearMap_single ρ D c

/-- *The action of the Hecke ring as a Hecke operator.* An element $`f = \sum_D c_D [D]` of
{lean}`𝕋 Δ H R` acts on an {lean}`H`-invariant vector {lean}`v` by
$`v \mapsto \sum_{gH} f(g) \rho(g) v`, the Hecke operator of the function
$`f(g) = \sum_D c_D 1_D(g)` on {lean}`G`. -/
theorem coe_invariantsAction_apply (f : 𝕋 Δ H R) (v : invariants (ρ.comp H.subtype)) :
    (invariantsAction ρ f v : V) = ρ.heckeOperator H
      (fun g ↦ ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H H).indicator 1 g) v := by
  rw [heckeOperator_sum _ _ _ fun D _ ↦
      (Subgroup.isCosetSystem_out_mul H H (D.rep : G)).finite_support_indicator 1,
    ← AlgHom.toLinearMap_apply, toLinearMap_invariantsAction, invariantsActionLinearMap_apply,
    sum_def, LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, HeckeCoset.coe_invariantsHecke]

/-- *The action of a double coset through its left cosets.* If $`D = \bigsqcup_i b_i H` for a finite
coset system {lean}`b`, then {lean}`D` acts on an {lean}`H`-invariant vector {lean}`v` by
$`\sum_i \rho(b_i) v`. -/
theorem coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem (D : HeckeCoset Δ H H)
    {ι : Type*} [Fintype ι] {b : ι → G} (hb : H.IsCosetSystem H (D.rep : G) b)
    (v : invariants (ρ.comp H.subtype)) :
    (invariantsAction ρ (single R D 1) v : V) = ∑ i, ρ (b i) (v : V) := by
  rw [invariantsAction_single, one_smul, D.invariantsHecke_eq_sum_of_isCosetSystem ρ hb]

/-- *The action of the double coset of an element through its left cosets.* If
$`H g H = \bigsqcup_i b_i H` for $`g \in \Delta` and a finite coset system {lean}`b`, then the
double coset of {lean}`g` acts on an {lean}`H`-invariant vector {lean}`v` by $`\sum_i \rho(b_i) v`.
-/
theorem coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem (g : Δ) {ι : Type*}
    [Fintype ι] {b : ι → G} (hb : H.IsCosetSystem H (g : G) b)
    (v : invariants (ρ.comp H.subtype)) :
    (invariantsAction ρ (single R (HeckeCoset.mk H H g) 1) v : V) = ∑ i, ρ (b i) (v : V) :=
  coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem ρ _
    ((Subgroup.isCosetSystem_congr_of_mem (HeckeCoset.rep_mk_mem_doubleCoset g)).mpr hb) v

end HeckeCosetModule

namespace HeckeCoset

variable {Γ₁ Γ₂ Γ₃ : Subgroup G}

/-- *The opposite actions compose in the reverse order.* For composable double cosets {lean}`D₁` and
{lean}`D₂`, applying the opposite action of {lean}`D₁` and then that of {lean}`D₂` is the opposite
action of the mixed-level product $`[D_1] \cdot [D_2]`, weighted by its coefficients. -/
theorem invariantsHeckeOpposite_comp [IsHeckeTriple Δ Γ₁ Γ₂] [IsHeckeTriple Δ Γ₂ Γ₃]
    [IsHeckeTriple Δ Γ₁ Γ₃] (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃) :
    (D₂.invariantsHeckeOpposite ρ).comp (D₁.invariantsHeckeOpposite ρ) =
      (HeckeCosetModule.mul R (HeckeCosetModule.single R D₁ 1)
        (HeckeCosetModule.single R D₂ 1)).sum fun E c ↦ c • E.invariantsHeckeOpposite ρ := by
  rw [invariantsHeckeOpposite_def, invariantsHeckeOpposite_def, invariantsHecke_comp,
    ← HeckeCosetModule.invLinearEquiv_single, ← HeckeCosetModule.invLinearEquiv_single,
    ← HeckeCosetModule.invLinearEquiv_mul, HeckeCosetModule.sum_invLinearEquiv]
  simp only [invariantsHeckeOpposite_def]

end HeckeCoset

namespace HeckeCosetModule

variable [IsHeckeTriple Δ H H]

/-- *The action of the opposite Hecke ring on invariants.* The element $`\operatorname{op} f` of
{lean}`(𝕋 Δ H R)ᵐᵒᵖ` acts on the {lean}`H`-invariants of {lean}`ρ` through the inversion
$`\iota(f) \in \mathbb{T} \Delta^{-1} H R`; a double coset acts by
{name}`HeckeCoset.invariantsHeckeOpposite`. This is an {lean}`R`-algebra homomorphism, so the
{lean}`H`-invariants are a right module over {lean}`𝕋 Δ H R`. -/
noncomputable def invariantsActionOpposite :
    (𝕋 Δ H R)ᵐᵒᵖ →ₐ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  (invariantsAction (Δ := Δ⁻¹) ρ).comp (AlgEquiv.opComm (invAlgEquiv R)).toAlgHom

/-- $`\operatorname{op} f` acts as the inversion of {lean}`f` in {lean}`𝕋 Δ⁻¹ H R`. -/
@[simp]
theorem invariantsActionOpposite_op (f : 𝕋 Δ H R) :
    invariantsActionOpposite ρ (MulOpposite.op f) = invariantsAction ρ (invLinearEquiv R f) := by
  simp [invariantsActionOpposite]

/-- A multiple $`c [D]` of a double coset acts in the opposite convention as {lean}`c` times
{name}`HeckeCoset.invariantsHeckeOpposite`. -/
theorem invariantsActionOpposite_op_single (D : HeckeCoset Δ H H) (c : R) :
    invariantsActionOpposite ρ (MulOpposite.op (single R D c)) =
      c • D.invariantsHeckeOpposite ρ := by
  rw [invariantsActionOpposite_op, invLinearEquiv_single, invariantsAction_single,
    HeckeCoset.invariantsHeckeOpposite_def]

end HeckeCosetModule
