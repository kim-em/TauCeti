/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coset
public import TauCeti.NumberTheory.HeckeRing.Multiplication
import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Normalizer
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke sums on representations

Let $`D = \Gamma_1 \delta \Gamma_2` be a double coset in a group $`G` with finitely many right
cosets of $`\Gamma_1`, with chosen representative $`\delta = \operatorname{out}(D)`. Let $`\rho` be
a representation of a submonoid $`\Delta' \le G` containing $`\delta` and $`\Gamma_2` on an
$`R`-module $`V`. For semirings $`R`, $`S` and a ring homomorphism $`\sigma` from $`R` to $`S`, let
$`q \colon V \to W`, semilinear over $`\sigma`, be a semilinear map to an $`S`-module $`W`. The
decomposition $`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 a_v` into right cosets with
representatives $`a_v = \operatorname{rightCosetRep}(D, v)` defines the *Hecke sum*

$`\operatorname{heckeSum}(D, \rho, q) = \sum_v q \circ \rho(a_v)`, a $`\sigma`-semilinear map from
$`V` to $`W`,

the sum over the chosen representatives. Taking $`S = R` and $`\sigma = \operatorname{id}_R`
({name}`RingHom.id`) recovers linear maps over $`R`; allowing a different $`S` also covers maps that
extend or twist the coefficients. The two invariance theorems are Shimura's, §3.4, transposed from
functions to a representation:

* when $`q` is $`\Gamma_1`-invariant — $`q \circ \rho(\gamma_1) = q` for $`\gamma_1 \in \Gamma_1` —
  the sum is *independent of the representatives*
  ({forward (full := HeckeCoset.heckeSum_eq_sum_of_rightCosets)}`heckeSum_eq_sum_of_rightCosets`):
  any family $`(a_i)` naming each right coset of $`\Gamma_1 \delta \Gamma_2` exactly once gives the
  same map;
* under the same hypothesis the sum is *$`\Gamma_2`-invariant*
  ({forward (full := HeckeCoset.heckeSum_comp_of_mem)}`heckeSum_comp_of_mem`):
  $`\operatorname{heckeSum}(D, \rho, q) \circ \rho(\gamma) = \operatorname{heckeSum}(D, \rho, q)`
  for $`\gamma \in \Gamma_2`, because right multiplication by $`\gamma` permutes the right cosets
  $`\Gamma_1 a_v`.

The second statement is what lets the Hecke sum descend to the $`\Gamma_2`-coinvariants of $`V` when
$`q` is the projection onto the $`\Gamma_1`-coinvariants: a double coset then induces a map
$`V_{\Gamma_2} \to V_{\Gamma_1}`, the Hecke operator on coinvariants. That descent is carried out
where the coinvariants are, for the modular symbols in
{module -checked}`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Basic`; here $`q` is an
arbitrary $`\Gamma_1`-invariant map so that the two theorems apply to coinvariants formed over any
group whose image in $`G` is $`\Gamma_1`.

The slash sums of {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` are the same
construction for the right action of $`\operatorname{GL}(2, \mathbb{Q})` on functions
$`\mathbb{H} \to \mathbb{C}`, where invariance under $`\Gamma_1` is invariance of the function
itself and the sum acts on invariants rather than descending to coinvariants.

In contrast to the right-coset sum above, let $`\rho` be a representation of $`G` and suppose
$`D = \Gamma_1 \delta \Gamma_2` has a finite decomposition $`D = \bigsqcup_i b_i \Gamma_2` into left
cosets of $`\Gamma_2`. Applying {name}`Representation.heckeOperator` to the indicator of $`D` gives
an operator that restricts to a map from $`\Gamma_2`-invariants to $`\Gamma_1`-invariants, sending
$`v` to $`\sum_i \rho(b_i) v`. In the opposite convention, a double coset
$`D = \bigsqcup_i \Gamma_1 a_i` that is a finite union of right cosets acts from
$`\Gamma_1`-invariants to $`\Gamma_2`-invariants by $`v \mapsto \sum_i \rho(a_i^{-1}) v`: this is
the operator of the inverted double coset $`\Gamma_2 \delta^{-1} \Gamma_1`
({name}`HeckeCoset.invEquiv`).

## Main definitions

* {forward}`HeckeCoset.heckeSum`: the sum $`\sum_v q \circ \rho(a_v)` over the chosen right-coset
  representatives.
* {forward}`HeckeCoset.invariantsHecke`: the restriction of {name}`Representation.heckeOperator` for
  the double coset indicator to a map from $`\Gamma_2`-invariants to $`\Gamma_1`-invariants.
* {forward}`HeckeCoset.invariantsHeckeOpposite`: the operator of a double coset in the opposite
  convention, from $`\Gamma_1`-invariants to $`\Gamma_2`-invariants.

## Main results

* {name}`Representation.comp_eq_of_rightCoset_eq` (in {module}`TauCeti.RepresentationTheory.Coset`):
  for $`\Gamma_1`-invariant $`q`, $`q \circ \rho(x)` depends only on the right coset $`\Gamma_1 x`.
* {forward}`HeckeCoset.heckeSum_zero` and {forward}`HeckeCoset.heckeSum_add`: additivity in the
  target map.
* {forward}`HeckeCoset.heckeSum_eq_sum_of_rightCosets`: the choice-free description of the Hecke
  sum.
* {forward}`HeckeCoset.heckeSum_comp_of_mem`: the Hecke sum of a $`\Gamma_1`-invariant map is
  $`\Gamma_2`-invariant.
* {forward}`HeckeCoset.heckeSum_comp_of_mem_normalizer`: an element normalizing both flanks and
  fixing the double coset intertwines the Hecke sum with its induced target action.
* {forward}`HeckeCoset.heckeSum_eq_comp_of_mem_normalizer` and
  {forward}`HeckeCoset.heckeSum_mk_eq_comp_of_mem_normalizer`: when the double coset
  $`\Gamma g \Gamma` is the single right coset $`\Gamma g` (for $`g` normalizing $`\Gamma`, for
  instance $`\Gamma` normal), the Hecke sum of a $`\Gamma`-invariant map is $`q \circ \rho(g)`.
* {forward}`HeckeCoset.invariantsHecke_apply` and
  {forward}`HeckeCoset.invariantsHecke_eq_sum_of_isCosetSystem`: the sum formulas on invariants
  using canonical or arbitrary left coset representatives.
* {forward}`HeckeCoset.invariantsHecke_map`: equivariance of
  {forward (full := HeckeCoset.invariantsHecke)}`invariantsHecke` under the maps induced by
  intertwining maps on subgroup invariants via {name}`Representation.IntertwiningMap.invariantsMap`.
* {forward}`HeckeCoset.invariantsHecke_comp`: composition on invariants is given by the mixed-level
  product {name}`HeckeCosetModule.mul`.
* {forward}`HeckeCoset.invariantsHecke_one`: the identity double coset acts as the identity.
* {forward}`HeckeCoset.invariantsHeckeOpposite_eq_sum_of_rightCosets`: if
  $`D = \bigsqcup_i \Gamma_1 a_i`, the opposite operator of $`D` is
  $`v \mapsto \sum_i \rho(a_i^{-1}) v`; {forward}`HeckeCoset.invariantsHeckeOpposite_apply` is the
  same at the chosen representatives
  {name (scope := "TauCeti.NumberTheory.HeckeRing.Basic")}`HeckeCoset.rightCosetRep`.
* {forward}`HeckeCoset.invariantsHeckeOpposite_map` and
  {forward}`HeckeCoset.invariantsHeckeOpposite_one`: the opposite operators commute with
  intertwining maps, and the identity double coset acts as the identity. Their reversed composition
  law, which needs the inversion anti-isomorphism, is
  {name (scope := "TauCeti.NumberTheory.HeckeRing.InvariantsAction")}`HeckeCoset.invariantsHeckeOpposite_comp`
  in {module -checked}`TauCeti.NumberTheory.HeckeRing.InvariantsAction`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Ch. 3, §3.4, (3.4.1) and Proposition 3.37.
* The invariants construction follows the abstract design of the Imperial College London [FLT
  project](https://github.com/ImperialCollegeLondon/FLT), its abstract Hecke operator in
  [FLT/AutomorphicForm/QuaternionAlgebra/HeckeOperators/Abstract.lean](https://github.com/ImperialCollegeLondon/FLT/blob/main/FLT/AutomorphicForm/QuaternionAlgebra/HeckeOperators/Abstract.lean).
-/

public section

open DoubleCoset

open scoped Pointwise

namespace HeckeCoset

section Invariants

open Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  {Δ : Submonoid G} {Γ₁ Γ₂ : Subgroup G}

/-- For a finite decomposition $`D = \bigsqcup_i b_i \Gamma_2`, the Hecke operator sends a
{lean}`Γ₂`-invariant vector $`v` to the {lean}`Γ₁`-invariant sum of $`\rho(b_i)v`
({forward}`invariantsHecke_eq_sum_of_isCosetSystem`). The definition needs no finiteness: it
restricts {name}`Representation.heckeOperator`, which uses the {name}`finsum` convention. -/
noncomputable def invariantsHecke (D : HeckeCoset Δ Γ₁ Γ₂) (ρ : Representation R G V) :
    invariants (ρ.comp Γ₂.subtype) →ₗ[R] invariants (ρ.comp Γ₁.subtype) :=
  let f := (doubleCoset (D.rep : G) Γ₁ Γ₂).indicator (1 : G → R)
  ((ρ.heckeOperator Γ₂ f).comp (invariants (ρ.comp Γ₂.subtype)).subtype).codRestrict _
    fun v ↦ by
      classical
      have hright (x k : G) (hk : k ∈ Γ₂) : f (x * k) = f x :=
        indicator_doubleCoset_mul_right (D.rep : G) x hk
      have hleft (k : Γ₁) (x : G) : (1 : Γ₁ →* R) k * f (k * x) = f x := by
        rw [MonoidHom.one_apply, one_mul]
        exact indicator_doubleCoset_mul_left (D.rep : G) x k.property
      have hv : (v : V) ∈ weightSpace (ρ.comp Γ₂.subtype) 1 := by
        simpa only [weightSpace_one] using v.property
      rw [← weightSpace_one (ρ.comp Γ₁.subtype)]
      exact heckeOperator_apply_mem_weightSpace hright hleft hv

/-- Coercing {name}`invariantsHecke` to the representation space gives the underlying Hecke
operator. -/
@[simp] theorem coe_invariantsHecke (D : HeckeCoset Δ Γ₁ Γ₂) (ρ : Representation R G V)
    (v : invariants (ρ.comp Γ₂.subtype)) :
    (D.invariantsHecke ρ v : V) =
      ρ.heckeOperator Γ₂ ((doubleCoset (D.rep : G) Γ₁ Γ₂).indicator (1 : G → R)) v := by
  rw [invariantsHecke, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply]

variable (D : HeckeCoset Δ Γ₁ Γ₂) (ρ : Representation R G V)

/-- The value of {name}`invariantsHecke` can be computed with any finite left coset system for
the double coset represented by {lean}`D.rep`. -/
theorem invariantsHecke_eq_sum_of_isCosetSystem
    {ι : Type*} [Fintype ι] {a : ι → G} (ha : Γ₁.IsCosetSystem Γ₂ (D.rep : G) a)
    (v : invariants (ρ.comp Γ₂.subtype)) :
    (D.invariantsHecke ρ v : V) = ∑ i, ρ (a i) (v : V) := by
  classical
  have hv : (v : V) ∈ weightSpace (ρ.comp Γ₂.subtype) 1 :=
    by simpa only [weightSpace_one] using v.property
  rw [coe_invariantsHecke, heckeOperator_apply_eq_sum
      (fun x _ hk ↦ indicator_doubleCoset_mul_right (H := (Γ₁ : Set G)) _ x hk) hv
      (s := Finset.univ) ha.injective.injOn]
  · simp only [Set.indicator_of_mem (ha.mem_doubleCoset _), Pi.one_apply, one_smul]
  · intro x hx
    obtain ⟨i, hi⟩ := (Subgroup.isCosetSystem_iff_injective_and_range_eq.mp ha).2.ge
      ⟨x, Set.mem_of_indicator_ne_zero hx, rfl⟩
    exact ⟨i, Finset.mem_univ i, hi⟩

-- Use the sum formulas explicitly: the linear map already simplifies by the usual linear map
-- rules, without expanding its applications into sums over `Quotient.out`.
/-- The value of {name}`invariantsHecke` is the sum over the canonical left coset representatives
$`\operatorname{out}(i) \cdot \operatorname{rep}(D)`. -/
theorem invariantsHecke_apply [Fintype (DecompQuotient Γ₁ Γ₂ (D.rep : G))]
    (v : invariants (ρ.comp Γ₂.subtype)) :
    (D.invariantsHecke ρ v : V) =
      ∑ i : DecompQuotient Γ₁ Γ₂ (D.rep : G), ρ ((i.out : G) * D.rep) (v : V) :=
  D.invariantsHecke_eq_sum_of_isCosetSystem ρ (Subgroup.isCosetSystem_out_mul Γ₁ Γ₂ _) v

variable {ρ}

/-- An intertwining map {lean}`φ` induces maps on the invariants for {lean}`Γ₂` and {lean}`Γ₁`
that commute with {name}`invariantsHecke` for a double coset of finite left coset index. -/
theorem invariantsHecke_map [Finite (DecompQuotient Γ₁ Γ₂ (D.rep : G))]
    {W : Type*} [AddCommGroup W] [Module R W] {σ : Representation R G W}
    (φ : ρ.IntertwiningMap σ) :
    (φ.res Γ₁.subtype).invariantsMap ∘ₗ D.invariantsHecke ρ =
      D.invariantsHecke σ ∘ₗ (φ.res Γ₂.subtype).invariantsMap := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hfin : (Function.support fun q : G ⧸ Γ₂ ↦
      (doubleCoset (D.rep : G) Γ₁ Γ₂).indicator (1 : G → R) q.out).Finite :=
    (Subgroup.isCosetSystem_out_mul Γ₁ Γ₂ (D.rep : G)).finite_support_indicator 1
  simp only [LinearMap.comp_apply, IntertwiningMap.coe_invariantsMap_apply,
    IntertwiningMap.coe_res, invariantsHecke, LinearMap.codRestrict_apply, Submodule.subtype_apply]
  simpa only [IntertwiningMap.toLinearMap_apply] using
    heckeOperator_apply_map hfin φ.toLinearMap
      (fun g _ ↦ IntertwiningMap.isIntertwining ρ σ φ g) (v : V)

section Composition

variable {Γ₃ : Subgroup G} [IsHeckeTriple Δ Γ₁ Γ₂] [IsHeckeTriple Δ Γ₂ Γ₃]
  [IsHeckeTriple Δ Γ₁ Γ₃]

/-- For composable Hecke cosets {lean}`D₁` and {lean}`D₂`, the mixed-level product acts on
{lean}`Γ₃`-invariants by first applying {lean}`D₂.invariantsHecke ρ`, then
{lean}`D₁.invariantsHecke ρ`. The coefficients of {name}`HeckeCosetModule.mul` weight the output
operators. -/
theorem invariantsHecke_comp (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃)
    (ρ : Representation R G V) :
    (D₁.invariantsHecke ρ).comp (D₂.invariantsHecke ρ) =
      (HeckeCosetModule.mul R (HeckeCosetModule.single R D₁ 1) (HeckeCosetModule.single R D₂ 1)).sum
        (fun E c ↦ c • E.invariantsHecke ρ) := by
  classical
  let a (i : DecompQuotient Γ₁ Γ₂ (D₁.rep : G)) : G := (i.out : G) * D₁.rep
  let f (E : HeckeCoset Δ Γ₁ Γ₃) : G → R :=
    (doubleCoset (E.rep : G) Γ₁ Γ₃).indicator (1 : G → R)
  let g : G → R := (doubleCoset (D₂.rep : G) Γ₂ Γ₃).indicator (1 : G → R)
  let P := HeckeCosetModule.mul R (HeckeCosetModule.single R D₁ 1) (HeckeCosetModule.single R D₂ 1)
  have hg (x k : G) (hk : k ∈ Γ₃) : g (x * k) = g x :=
    indicator_doubleCoset_mul_right (D₂.rep : G) x hk
  have hgfin : (Function.support fun q : G ⧸ Γ₃ ↦ g q.out).Finite :=
    (Subgroup.isCosetSystem_out_mul Γ₂ Γ₃ (D₂.rep : G)).finite_support_indicator 1
  ext v : 1
  apply Subtype.ext
  have hv : (v : V) ∈ weightSpace (ρ.comp Γ₃.subtype) 1 := by
    simpa only [weightSpace_one] using v.property
  have hconv : (fun x ↦ ∑ i, g ((a i)⁻¹ * x)) =
      (fun x ↦ ∑ E ∈ P.support, P E * f E x) := funext (sum_indicator_mul D₁ D₂)
  have hcomp : ((D₁.invariantsHecke ρ).comp (D₂.invariantsHecke ρ) v : V) =
      ρ.heckeOperator Γ₃ (fun x ↦ ∑ i, g ((a i)⁻¹ * x)) v := by
    have hsum : ρ.heckeOperator Γ₃ (fun x ↦ ∑ i, g ((a i)⁻¹ * x)) =
        ∑ i, ρ.heckeOperator Γ₃ (fun x ↦ g ((a i)⁻¹ * x)) := by
      simpa only [one_mul, one_smul] using
        heckeOperator_sum (ρ := ρ) Finset.univ (fun _ ↦ (1 : R)) (fun i x ↦ g ((a i)⁻¹ * x))
          (fun i _ ↦ QuotientGroup.finite_support_comp_inv_mul hg hgfin (a i))
    rw [LinearMap.comp_apply, invariantsHecke_apply, hsum]
    simp only [LinearMap.sum_apply,
      heckeOperator_apply_comp_inv_mul hg hv, coe_invariantsHecke, a, g]
  rw [hcomp, hconv, heckeOperator_sum _ _ _ fun E _ ↦
    (Subgroup.isCosetSystem_out_mul Γ₁ Γ₃ (E.rep : G)).finite_support_indicator 1]
  simp only [HeckeCosetModule.sum_def, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, coe_invariantsHecke, f, P]

end Composition

/-- *The identity double coset acts as the identity* on the {lean}`H`-invariants. -/
@[simp]
theorem invariantsHecke_one {H : Subgroup G} (ρ : Representation R G V) :
    (1 : HeckeCoset Δ H H).invariantsHecke ρ = 1 := by
  ext v
  have hrep : (((1 : HeckeCoset Δ H H).rep : Δ) : G) ∈ doubleCoset (1 : G) H H :=
    rep_mk_mem_doubleCoset (H₁ := H) (H₂ := H) ⟨1, Δ.one_mem⟩
  rw [invariantsHecke_eq_sum_of_isCosetSystem _ ρ
    ((Subgroup.isCosetSystem_congr_of_mem hrep).2 (Subgroup.isCosetSystem_one H)) v]
  simp

end Invariants

section Opposite

open Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  {Δ : Submonoid G} {Γ₁ Γ₂ : Subgroup G} (ρ : Representation R G V)

/-- *The Hecke operator of a double coset in the opposite convention.* For a double coset
$`D = \Gamma_1 g \Gamma_2 = \bigsqcup_i \Gamma_1 a_i` that is a finite union of right cosets of
{lean}`Γ₁` (as it is for a Hecke triple $`(\Gamma_1, \Delta, \Gamma_2)`), the operator from
{lean}`Γ₁`-invariants to {lean}`Γ₂`-invariants sending $`v` to $`\sum_i \rho(a_i^{-1}) v`
({forward}`HeckeCoset.invariantsHeckeOpposite_eq_sum_of_rightCosets`). It is the operator
{name}`HeckeCoset.invariantsHecke` of the inverted double coset $`\Gamma_2 g^{-1} \Gamma_1` of
$`\Delta^{-1}`. -/
noncomputable def invariantsHeckeOpposite (D : HeckeCoset Δ Γ₁ Γ₂) :
    invariants (ρ.comp Γ₁.subtype) →ₗ[R] invariants (ρ.comp Γ₂.subtype) :=
  (invEquiv D).invariantsHecke ρ

/-- The opposite action of {lean}`D` is the action of the inverted double coset. -/
theorem invariantsHeckeOpposite_def (D : HeckeCoset Δ Γ₁ Γ₂) :
    D.invariantsHeckeOpposite ρ = (invEquiv D).invariantsHecke ρ :=
  (rfl)

/-- *The opposite action through right cosets.* If the right cosets $`\Gamma_1 a_i` are pairwise
distinct and cover $`D = \Gamma_1 g \Gamma_2`, then {lean}`D` acts on a {lean}`Γ₁`-invariant vector
{lean}`v` by $`\sum_i \rho(a_i^{-1}) v`. -/
theorem invariantsHeckeOpposite_eq_sum_of_rightCosets (D : HeckeCoset Δ Γ₁ Γ₂) {ι : Type*}
    [Fintype ι] {a : ι → G}
    (hcover : doubleCoset (D.rep : G) Γ₁ Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G))
    (v : invariants (ρ.comp Γ₁.subtype)) :
    (D.invariantsHeckeOpposite ρ v : V) = ∑ i, ρ (a i)⁻¹ (v : V) :=
  (invEquiv D).invariantsHecke_eq_sum_of_isCosetSystem ρ
    ((Subgroup.isCosetSystem_congr_of_mem (rep_invEquiv_mem_doubleCoset D)).mpr
      (Subgroup.isCosetSystem_inv_of_rightCosets hcover hinj)) v

/-- The opposite action of {lean}`D` is the sum over the inverses of the chosen right-coset
representatives {name (scope := "TauCeti.NumberTheory.HeckeRing.Basic")}`HeckeCoset.rightCosetRep`.
-/
theorem invariantsHeckeOpposite_apply (D : HeckeCoset Δ Γ₁ Γ₂)
    [Fintype (DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹)] (v : invariants (ρ.comp Γ₁.subtype)) :
    (D.invariantsHeckeOpposite ρ v : V) =
      ∑ w : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹, ρ (rightCosetRep D w)⁻¹ (v : V) := by
  refine D.invariantsHeckeOpposite_eq_sum_of_rightCosets ρ ?_ (op_rightCosetRep_smul_injective D) v
  rw [rep_def]
  exact doubleCoset_eq_iUnion_rightCosetRep D

variable {ρ} in
/-- An intertwining map {lean}`φ` commutes with the opposite actions of a double coset on the
invariants of its source and target. -/
theorem invariantsHeckeOpposite_map (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₂ Γ₁ ((invEquiv D).rep : G))] {W : Type*} [AddCommGroup W]
    [Module R W] {σ : Representation R G W}
    (φ : ρ.IntertwiningMap σ) :
    (φ.res Γ₂.subtype).invariantsMap ∘ₗ D.invariantsHeckeOpposite ρ =
      D.invariantsHeckeOpposite σ ∘ₗ (φ.res Γ₁.subtype).invariantsMap :=
  (invEquiv D).invariantsHecke_map φ

/-- The identity double coset acts as the identity in the opposite convention. -/
@[simp]
theorem invariantsHeckeOpposite_one {H : Subgroup G} :
    (1 : HeckeCoset Δ H H).invariantsHeckeOpposite ρ = 1 := by
  rw [invariantsHeckeOpposite_def, invEquiv_one, invariantsHecke_one]

end Opposite

variable {G : Type*} [Group G] {Δ Δ' : Submonoid G} {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
  {R S V W : Type*} [Semiring R] [Semiring S] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module S W] {σ : R →+* S}
  (ρ : Representation R Δ' V)

variable (hD : (D.out : G) ∈ Δ') (hΓ₂ : Γ₂.toSubmonoid ≤ Δ') (q : V →ₛₗ[σ] W)
  [Finite (DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹)]

/-- A chosen finite enumeration of the right-coset index. A Hecke triple supplies the
{name}`Finite` assumption, but the sum needs only finiteness of this index. -/
noncomputable local instance : Fintype (DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) := Fintype.ofFinite _

/-- *The Hecke sum of a double coset on a representation.* For
$`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 a_v` with
$`a_v = \operatorname{rightCosetRep}(D, v)`, this is $`\sum_v q \circ \rho(a_v)`, a
$`\sigma`-semilinear map from $`V` to $`W`.

⚠ It is a sum over the _chosen_ representatives {lean}`D.out` and $`\operatorname{out}(v)`, and for
an arbitrary {lean}`q` it depends on them. For a {lean}`Γ₁`-invariant {lean}`q` it does not
({forward}`heckeSum_eq_sum_of_rightCosets`), and it is then {lean}`Γ₂`-invariant
({forward}`heckeSum_comp_of_mem`).

The representatives act through {lean}`ρ` because they lie in {lean}`Δ'`: only the chosen
{lean}`D.out` and {lean}`Γ₂` are required to ({name}`rightCosetRep_mem`), not the whole of
{lean}`Δ`. -/
noncomputable def heckeSum : V →ₛₗ[σ] W :=
  ∑ v, q ∘ₛₗ ρ ⟨rightCosetRep D v, rightCosetRep_mem D hD hΓ₂ v⟩

/-- The defining equation of {name}`heckeSum`. Since {name}`heckeSum` is not {attr}`@[expose]`, a
downstream module rewrites with this instead of unfolding the body. -/
theorem heckeSum_def :
    heckeSum D ρ hD hΓ₂ q =
      ∑ v, q ∘ₛₗ ρ ⟨rightCosetRep D v, rightCosetRep_mem D hD hΓ₂ v⟩ := (rfl)

/-- The Hecke sum, evaluated: $`\operatorname{heckeSum}(D, \rho, q)(x) = \sum_v q(\rho(a_v)(x))`. -/
theorem heckeSum_apply (x : V) :
    heckeSum D ρ hD hΓ₂ q x =
      ∑ v, q (ρ ⟨rightCosetRep D v, rightCosetRep_mem D hD hΓ₂ v⟩ x) := by
  simp only [heckeSum_def, LinearMap.sum_apply, LinearMap.comp_apply]

/-- The Hecke sum of the zero map is zero. -/
@[simp]
theorem heckeSum_zero : heckeSum D ρ hD hΓ₂ (0 : V →ₛₗ[σ] W) = 0 := by
  ext x
  simp [heckeSum_apply]

/-- The Hecke sum is additive in the target map. -/
@[simp]
theorem heckeSum_add (q₁ q₂ : V →ₛₗ[σ] W) :
    heckeSum D ρ hD hΓ₂ (q₁ + q₂) = heckeSum D ρ hD hΓ₂ q₁ + heckeSum D ρ hD hΓ₂ q₂ := by
  ext x
  simp [heckeSum_apply, Finset.sum_add_distrib]

variable {q} (hΓ₁ : Γ₁.toSubmonoid ≤ Δ') (hq : ∀ γ (hγ : γ ∈ Γ₁), q ∘ₛₗ ρ ⟨γ, hΓ₁ hγ⟩ = q)

include hΓ₁ hq in
/-- *The Hecke sum of a {lean}`Γ₁`-invariant map is the sum over any decomposition of the double
coset into right cosets.* If the right cosets $`\Gamma_1 a_i` are pairwise distinct and cover
$`\Gamma_1 \operatorname{out}(D) \Gamma_2`, then
$`\operatorname{heckeSum}(D, \rho, q) = \sum_i q \circ \rho(a_i)`.

So the map is attached to the double coset itself: the representatives {lean}`D.out` and
$`\operatorname{out}(v)` that {name}`heckeSum` happens to pick are one such family, and every other
family gives the same map. The hypothesis {lean}`ha` records that the family lies in the monoid
{lean}`ρ` acts through; it is automatic when the family lies in the double coset and
$`\Gamma_1 \le \Delta'`. -/
theorem heckeSum_eq_sum_of_rightCosets {ι : Type*} [Fintype ι] (a : ι → G) (ha : ∀ i, a i ∈ Δ')
    (hcover : doubleCoset (D.out : G) Γ₁ Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G)) :
    heckeSum D ρ hD hΓ₂ q = ∑ i, q ∘ₛₗ ρ ⟨a i, ha i⟩ := by
  obtain ⟨φ, hbij, hφ⟩ := exists_bijective_rightCosetRep_smul_eq D a hcover hinj
  rw [heckeSum_def]
  exact (Fintype.sum_bijective φ hbij _ _ fun i ↦
    ρ.comp_eq_of_rightCoset_eq hΓ₁ hq (ha i) _ (hφ i)).symm

include hΓ₁ hq in
/-- *The Hecke sum of a {lean}`Γ₁`-invariant map is {lean}`Γ₂`-invariant.* For
$`\gamma \in \Gamma_2`,
$`\operatorname{heckeSum}(D, \rho, q) \circ \rho(\gamma) = \operatorname{heckeSum}(D, \rho, q)`.

This is the invariance needed to descend the sum to the {lean}`Γ₂`-coinvariants of {lean}`V`. -/
theorem heckeSum_comp_of_mem {γ : G} (hγ : γ ∈ Γ₂) :
    heckeSum D ρ hD hΓ₂ q ∘ₛₗ ρ ⟨γ, hΓ₂ hγ⟩ = heckeSum D ρ hD hΓ₂ q := by
  -- Composing the `v`-th summand with `ρ(γ)` gives the summand at the permuted index.
  have hperm (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
      (q ∘ₛₗ ρ ⟨rightCosetRep D v, rightCosetRep_mem D hD hΓ₂ v⟩) ∘ₛₗ ρ ⟨γ, hΓ₂ hγ⟩ =
        q ∘ₛₗ ρ ⟨rightCosetRep D ((⟨γ, hγ⟩ : Γ₂)⁻¹ • v),
          rightCosetRep_mem D hD hΓ₂ _⟩ := by
    have hmem : rightCosetRep D v * γ ∈ Δ' :=
      mul_mem (rightCosetRep_mem D hD hΓ₂ v) (hΓ₂ hγ)
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul]
    refine ρ.comp_eq_of_rightCoset_eq hΓ₁ hq hmem _ ((rightCoset_eq_iff Γ₁).mpr ?_)
    -- `aᵥ γ = δ (γ⁻¹ τᵥ)⁻¹` is a `Γ₁`-multiple of the representative of the class of `γ⁻¹ τᵥ`,
    -- which is the class `γ⁻¹ • v`.
    obtain ⟨γ₁, hγ₁, hsplit⟩ :=
      exists_mem_out_mul_inv_eq_mul_rightCosetRep D (mul_mem (inv_mem hγ) v.out.property)
    have hmk : (QuotientGroup.mk ⟨γ⁻¹ * (v.out : G), mul_mem (inv_mem hγ) v.out.property⟩ :
        DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) = (⟨γ, hγ⟩ : Γ₂)⁻¹ • v :=
      MulAction.Quotient.mk_smul_out _ (⟨γ, hγ⟩ : Γ₂)⁻¹ v
    have hprod : rightCosetRep D v * γ =
        γ₁ * rightCosetRep D ((⟨γ, hγ⟩ : Γ₂)⁻¹ • v) := by
      simpa only [hmk, mul_inv_rev, inv_inv, ← mul_assoc, rightCosetRep_def] using hsplit
    simpa [hprod, mul_inv_rev, mul_assoc] using inv_mem hγ₁
  refine LinearMap.ext fun x ↦ ?_
  simp only [heckeSum_def, LinearMap.comp_apply, LinearMap.sum_apply]
  -- `MulAction.toPerm` of `γ⁻¹` is the reindexing bijection.
  exact Fintype.sum_equiv (MulAction.toPerm (⟨γ, hγ⟩ : Γ₂)⁻¹) _ _ fun v ↦ by
    simpa only [MulAction.toPerm_apply, LinearMap.comp_apply] using
      LinearMap.congr_fun (hperm v) x

include hΓ₁ hq in
/-- A normalizing element fixing the double coset intertwines the Hecke sum with its action on the
target. The equation $`u \circ q = q \circ \rho(g)` expresses that target action without requiring
an action of the whole monoid on the target. -/
theorem heckeSum_comp_of_mem_normalizer {g : G} (hg : g ∈ Δ')
    (hg₁ : g ∈ Subgroup.normalizer (Γ₁ : Set G))
    (hg₂ : g ∈ Subgroup.normalizer (Γ₂ : Set G))
    (hconj : g⁻¹ * D.out * g ∈ doubleCoset (D.out : G) Γ₁ Γ₂)
    (u : W →ₗ[S] W) (hu : u ∘ₛₗ q = q ∘ₛₗ ρ ⟨g, hg⟩) :
    heckeSum D ρ hD hΓ₂ q ∘ₛₗ ρ ⟨g, hg⟩ = u ∘ₛₗ heckeSum D ρ hD hΓ₂ q := by
  classical
  have hdc := doubleCoset_eq_of_mem hconj
  have hcover := (doubleCoset_conj_eq_iUnion_rightCosets_conj_iff hg₁ hg₂ (rightCosetRep D)).mpr
    (doubleCoset_eq_iUnion_rightCosetRep D)
  rw [hdc] at hcover
  have hinj := (injective_rightCoset_conj_iff (rightCosetRep D) hg₁).mpr
    (op_rightCosetRep_smul_injective D)
  have hmem (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
      g⁻¹ * rightCosetRep D v * g ∈ Δ' := by
    have hx : g⁻¹ * rightCosetRep D v * g ∈ doubleCoset (D.out : G) Γ₁ Γ₂ :=
      hcover ▸ Set.mem_iUnion_of_mem v (mem_own_rightCoset Γ₁.toSubmonoid _)
    obtain ⟨a, ha, b, hb, heq⟩ := mem_doubleCoset.mp hx
    rw [heq]
    exact mul_mem (mul_mem (hΓ₁ ha) hD) (hΓ₂ hb)
  have hsum := heckeSum_eq_sum_of_rightCosets D ρ hD hΓ₂ hΓ₁ hq _ hmem hcover hinj
  conv_rhs => rw [hsum]
  ext x
  simp only [heckeSum_def, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hu' (y : V) : u (q y) = q (ρ ⟨g, hg⟩ y) := LinearMap.congr_fun hu y
  rw [hu']
  simp only [← mul_apply_eq_comp, ← map_mul]
  congr 3
  apply Subtype.ext
  simp [mul_assoc]

end HeckeCoset

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ Δ' : Submonoid G} {Γ : Subgroup G}
  {R S V W : Type*} [Semiring R] [Semiring S] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module S W] {σ : R →+* S}
  (ρ : Representation R Δ' V) (hΓ : Γ.toSubmonoid ≤ Δ') {q : V →ₛₗ[σ] W}

/-- *At a normalizing element the Hecke sum is a single term.* If $`g \in \Delta'` lies in the
double coset $`\Gamma \operatorname{out}(D) \Gamma` and normalizes {lean}`Γ`, the double coset is
the single right coset $`\Gamma g`, so for a {lean}`Γ`-invariant {lean}`q` the Hecke sum is
$`q \circ \rho(g)`. -/
theorem heckeSum_eq_comp_of_mem_normalizer (D : HeckeCoset Δ Γ Γ) (hD : (D.out : G) ∈ Δ')
    [Finite (DecompQuotient Γ Γ (D.out : G)⁻¹)]
    (hq : ∀ γ (hγ : γ ∈ Γ), q ∘ₛₗ ρ ⟨γ, hΓ hγ⟩ = q) {g : G} (hg : g ∈ Δ')
    (hgD : g ∈ doubleCoset (D.out : G) Γ Γ) (hgN : g ∈ Subgroup.normalizer (Γ : Set G)) :
    heckeSum D ρ hD hΓ q = q ∘ₛₗ ρ ⟨g, hg⟩ := by
  have hcover : doubleCoset (D.out : G) Γ Γ = ⋃ _ : Unit, MulOpposite.op g • (Γ : Set G) := by
    rw [Set.iUnion_const, ← doubleCoset_eq_rightCoset_of_mem_normalizer hgN,
      doubleCoset_eq_of_mem hgD]
  rw [heckeSum_eq_sum_of_rightCosets D ρ hD hΓ hΓ hq (fun _ : Unit ↦ g) (fun _ ↦ hg) hcover
    (Function.injective_of_subsingleton _), Fintype.sum_unique]

/-- *For {lean}`g` normalizing {lean}`Γ` the Hecke sum of $`\Gamma g \Gamma = \Gamma g` is
$`q \circ \rho(g)`.* For {lean}`g` in the normalizer of {lean}`Γ` (for instance when {lean}`Γ` is
normal) and {lean}`q` a {lean}`Γ`-invariant map, the Hecke sum over the double coset of {lean}`g` is
$`q \circ \rho(g)`, whichever representative the double coset has chosen. -/
theorem heckeSum_mk_eq_comp_of_mem_normalizer (g : Δ) (hg : (g : G) ∈ Δ')
    (hgN : (g : G) ∈ Subgroup.normalizer (Γ : Set G))
    (hD : ((mk Γ Γ g).out : G) ∈ Δ') [Finite (DecompQuotient Γ Γ ((mk Γ Γ g).out : G)⁻¹)]
    (hq : ∀ γ (hγ : γ ∈ Γ), q ∘ₛₗ ρ ⟨γ, hΓ hγ⟩ = q) :
    heckeSum (mk Γ Γ g) ρ hD hΓ q = q ∘ₛₗ ρ ⟨g, hg⟩ :=
  heckeSum_eq_comp_of_mem_normalizer ρ hΓ _ hD hq hg (rep_def (mk Γ Γ g) ▸ mem_doubleCoset_rep_mk g)
    hgN

end HeckeCoset

end
