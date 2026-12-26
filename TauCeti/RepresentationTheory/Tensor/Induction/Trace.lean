/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Quotient
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.Tensor.Induction.Basic

import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
import TauCeti.LinearAlgebra.PiTensorProduct.Trace
import TauCeti.RepresentationTheory.Character.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces and characters of tensor-induced representations

Applying {name}`LinearMap.trace_piTensorProduct_map_comp_reindex` to
{name}`Representation.wreathTensor` expresses the trace of a wreath tensor representation as a
product over the cycles of the underlying permutation. Pulling back along
{name}`Subgroup.monomialHom` and telescoping the transversal words {name}`TauCeti.lWord` via
{name}`Subgroup.monomialHom_orbit_prod` gives the trace formula for
{name}`Subgroup.tensorInducedRepresentation`: for any finite-index subgroup $`U \le G`, any left
transversal $`s`, and any representation $`\rho` of $`U` on a free module over a commutative
semiring $`R`, the trace at $`g \in G` is the product over the $`\langle g\rangle`-orbits on
$`G / U` of the trace of $`\rho` at the cycle monodromy $`r^{-1} \cdot g^m \cdot r \in U`.

Because the function $`u \mapsto \operatorname{trace}_R(\rho(u))` ({name}`LinearMap.trace` on $`M`)
is invariant under $`U`-conjugation, this orbit product depends only on the
$`U`-conjugation-invariant function $`f : U \to R` and not on the transversal $`s`, defining
{forward}`Subgroup.tensorIndClassFun` applied to $`U` and $`f`. For a normal subgroup $`H \le G`,
evaluating {forward}`Subgroup.tensorIndClassFun` at $`h \in H` expresses the factor product as the
values of $`f` at $`\tilde q^{-1} h \tilde q` (with $`\tilde q` the chosen representative
{name}`Quotient.out` of $`q`) for chosen ambient coset representatives in $`G / H` (independent of
the choice of representatives when $`f` is $`H`-conjugation-invariant).

## Main definitions

* {forward}`Subgroup.tensorIndClassFun`: canonical tensor-induced function on $`G` attached to a
  function $`U \to R` for a finite-index subgroup $`U \le G`.

## Main results

* {forward}`Representation.trace_wreathTensor`: trace formula for
  {name}`Representation.wreathTensor`.
* {forward}`Subgroup.tensorIndClassFun_one` and {forward}`Subgroup.tensorIndClassFun_mul`:
  multiplicativity of {forward}`Subgroup.tensorIndClassFun`.
* {forward}`Subgroup.trace_tensorInducedRepresentation` and
  {forward}`Subgroup.character_tensorInducedRepresentation`: transversal-independent orbit-product
  trace and character formulas for {name}`Subgroup.tensorInducedRepresentation`.
* {forward}`Subgroup.tensorIndClassFun_conj` and
  {forward}`Subgroup.tensorIndClassFun_mem_classFunction`: conjugation invariance of
  {forward}`Subgroup.tensorIndClassFun`.
* {forward}`Subgroup.tensorIndClassFun_apply_of_mem_of_normal`: evaluation on a normal subgroup.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_,
  Transactions of the American Mathematical Society 108 (1963), §§2–5.
* J.-P. Serre, _Linear Representations of Finite Groups_, Chapter 7.
-/

public section

open scoped TensorProduct

namespace Representation

/-- *Trace of a wreath tensor product representation.* At $`(a, \sigma)` in the permutation wreath
product $`(\iota \to D) \rtimes \operatorname{Perm}(\iota)`, the trace on {lean}`⨂[R] _ : ι, M`
equals the product over the cycles of $`\sigma` of the trace of {lean}`ρ` at the ordered cycle
product of {lean}`a`. -/
theorem trace_wreathTensor {R D M : Type*} [CommSemiring R] [Group D]
    [AddCommMonoid M] [Module R M] [Module.Free R M]
    (ρ : Representation R D M) (ι : Type*) [Finite ι] (a : TauCeti.WreathProduct D ι)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι)] :
    LinearMap.trace R (⨂[R] _ : ι, M) (ρ.wreathTensor ι a) =
      ∏ q : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι,
        LinearMap.trace R M
          (ρ (List.ofFn fun t : Fin (Function.minimalPeriod (a.right • ·) q.out) ↦
            a.left ((a.right⁻¹ ^ (t : ℕ)) q.out)).prod) := by
  let := Fintype.ofFinite ι
  rw [wreathTensor_apply, LinearMap.trace_piTensorProduct_map_comp_reindex]
  convert Finset.prod_congr rfl fun q _ ↦ ?_
  congr 1
  rw [map_list_prod, List.map_ofFn]
  rfl

end Representation

namespace Subgroup

/-- *The canonical tensor-induced function of a finite-index subgroup.* For a finite-index subgroup
$`U \le G` and a function $`f : U \to R` into a commutative monoid, {lean}`U.tensorIndClassFun f g`
is the product over the $`\langle g\rangle`-orbits on $`G / U` of {lean}`f` evaluated at the cycle
monodromy $`\tilde q^{-1} g^m \tilde q \in U` (with $`\tilde q \in G` the chosen representative, via
{name}`Quotient.out` twice, of the orbit $`q`).

When {lean}`f` is invariant under {lean}`U`-conjugation, {lean}`U.tensorIndClassFun f` is invariant
under {lean}`G`-conjugation ({forward}`Subgroup.tensorIndClassFun_conj`); separately, for any
representation $`\rho` of {lean}`U` on a free module $`M` over a commutative semiring {lean}`R`,
evaluating at the function $`u \mapsto \operatorname{trace}_R(\rho(u))` ({name}`LinearMap.trace` on
$`M`) agrees with
$`\operatorname{trace}_R(\operatorname{tensorInducedRepresentation}(U, s, \rho, g))` for every left
transversal $`s` ({forward}`Subgroup.trace_tensorInducedRepresentation`). -/
noncomputable def tensorIndClassFun {R : Type*} [CommMonoid R] {G : Type*} [Group G]
    (U : Subgroup G) [U.FiniteIndex] (f : U → R) (g : G) : R :=
  letI := U.fintypeQuotientOfFiniteIndex
  letI : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)) := Fintype.ofFinite _
  ∏ q : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
    f ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem U g q.out⟩

/-- The defining orbit-product formula for {name}`Subgroup.tensorIndClassFun` using any
{name}`Fintype` instance on the $`\langle g\rangle`-orbits of $`G / U`. -/
theorem tensorIndClassFun_def {R : Type*} [CommMonoid R] {G : Type*} [Group G]
    (U : Subgroup G) [U.FiniteIndex] (f : U → R) (g : G)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U))] :
    U.tensorIndClassFun f g =
      ∏ q : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
        f ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem U g q.out⟩ := by
  rw [tensorIndClassFun]
  convert rfl

/-- Tensor induction of the constant $`1` function is $`1`. -/
@[simp]
theorem tensorIndClassFun_one {R : Type*} [CommMonoid R] {G : Type*} [Group G]
    (U : Subgroup G) [U.FiniteIndex] (g : G) :
    U.tensorIndClassFun (1 : U → R) g = 1 := by
  simp [tensorIndClassFun]

/-- Tensor induction distributes over pointwise products on {lean}`U`. -/
@[simp]
theorem tensorIndClassFun_mul {R : Type*} [CommMonoid R] {G : Type*} [Group G]
    (U : Subgroup G) [U.FiniteIndex] (f₁ f₂ : U → R) (g : G) :
    U.tensorIndClassFun (f₁ * f₂) g =
      U.tensorIndClassFun f₁ g * U.tensorIndClassFun f₂ g := by
  simp [tensorIndClassFun, Finset.prod_mul_distrib]

/-- When $`f : U \to R` is invariant under {lean}`U`-conjugation,
{lean}`Subgroup.tensorIndClassFun U f g` can be evaluated using any choice of coset representatives
$`r : G / U \to G`. -/
theorem tensorIndClassFun_eq_prod_of_rep {R : Type*} [CommMonoid R] {G : Type*} [Group G]
    (U : Subgroup G) [U.FiniteIndex] {f : U → R} (hf : ∀ u v : U, f (v * u * v⁻¹) = f u)
    (r : G ⧸ U → G) (hr : ∀ q, (QuotientGroup.mk (r q) : G ⧸ U) = q) (g : G)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U))] :
    U.tensorIndClassFun f g =
      ∏ q : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
        f ⟨(r q.out)⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * r q.out,
          conj_pow_minimalPeriod_mem U g (hr q.out)⟩ := by
  rw [tensorIndClassFun_def]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  exact apply_conj_pow_minimalPeriod_eq_of_orbitRel hf g (MulAction.mem_orbit_self q.out)
    (hr q.out) (QuotientGroup.out_eq' q.out)

/-- *Trace of a tensor-induced representation.* For any finite-index subgroup $`U \le G`, any left
transversal {lean}`s`, and any representation {lean}`ρ` of {lean}`U` on a free {lean}`R`-module
{lean}`M`, the trace of {lean}`U.tensorInducedRepresentation s ρ g` equals
{lean}`U.tensorIndClassFun (fun u ↦ LinearMap.trace R M (ρ u)) g` and in particular does not depend
on {lean}`s`. -/
theorem trace_tensorInducedRepresentation {R G M : Type*} [CommSemiring R] [Group G]
    (U : Subgroup G) [U.FiniteIndex] (s : U.LeftTransversal)
    [AddCommMonoid M] [Module R M] [Module.Free R M]
    (ρ : Representation R U M) (g : G) :
    LinearMap.trace R (⨂[R] _ : G ⧸ U, M) (U.tensorInducedRepresentation s ρ g) =
      U.tensorIndClassFun (fun u ↦ LinearMap.trace R M (ρ u)) g := by
  let := U.fintypeQuotientOfFiniteIndex
  let := Fintype.ofFinite
    (MulAction.orbitRel.Quotient (Subgroup.zpowers (U.monomialHom s g).right) (G ⧸ U))
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U))
  have hdef : U.tensorInducedRepresentation s ρ g = ρ.wreathTensor (G ⧸ U) (U.monomialHom s g) :=
    LinearMap.ext fun z ↦ Subgroup.tensorInducedRepresentation_apply U s ρ g z
  rw [hdef, Representation.trace_wreathTensor, tensorIndClassFun_eq_prod_of_rep U
    (fun u v ↦ ρ.trace_conj u v) (U.leftTransversalRep s) (U.leftTransversalRep_mk s)]
  let qEquiv : MulAction.orbitRel.Quotient (Subgroup.zpowers (U.monomialHom s g).right) (G ⧸ U) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U) :=
    Quotient.congrRight fun x y ↦ by
      simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      constructor <;> rintro ⟨⟨_, k, rfl⟩, hy⟩
      · refine ⟨⟨g ^ k, k, rfl⟩, ?_⟩
        -- Unfold the `zpowers` subtype action into group powers.
        change g ^ k • y = x
        rwa [Subgroup.smul_def, Equiv.Perm.smul_def, monomialHom_right_zpow] at hy
      · refine ⟨⟨(U.monomialHom s g).right ^ k, k, rfl⟩, ?_⟩
        -- Unfold the `zpowers` subtype action into group powers.
        change g ^ k • y = x at hy
        rwa [Subgroup.smul_def, Equiv.Perm.smul_def, monomialHom_right_zpow]
  refine Fintype.prod_equiv qEquiv _ _ fun q ↦ ?_
  rw [monomialHom_orbit_prod U s g q.out]
  refine apply_conj_pow_minimalPeriod_eq_of_orbitRel
    (f := fun u ↦ LinearMap.trace R M (ρ u)) (fun u v ↦ ρ.trace_conj u v) g ?_
    (U.leftTransversalRep_mk s (qEquiv q).out) (U.leftTransversalRep_mk s q.out)
  exact Setoid.symm' _ (Quotient.rel_out_congrRight_out _ q)

/-- *Character of a tensor-induced representation.* Over any field {lean}`k`, the character of
{lean}`U.tensorInducedRepresentation s ρ` equals {lean}`U.tensorIndClassFun ρ.character`. -/
theorem character_tensorInducedRepresentation {k G V : Type*} [Field k] [Group G]
    (U : Subgroup G) [U.FiniteIndex] (s : U.LeftTransversal)
    [AddCommGroup V] [Module k V]
    (ρ : Representation k U V) :
    (U.tensorInducedRepresentation s ρ).character = U.tensorIndClassFun ρ.character := by
  ext g
  exact trace_tensorInducedRepresentation U s ρ g

private theorem tensorIndClassFun_inv_mul_mul {R G : Type*} [CommMonoid R] [Group G]
    (U : Subgroup G) [U.FiniteIndex] {f : U → R}
    (hf : ∀ u v : U, f (v * u * v⁻¹) = f u) (g r : G) :
    U.tensorIndClassFun f (r⁻¹ * g * r) = U.tensorIndClassFun f g := by
  let := U.fintypeQuotientOfFiniteIndex
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers (r⁻¹ * g * r)) (G ⧸ U))
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U))
  rw [tensorIndClassFun_def, tensorIndClassFun_def]
  exact Fintype.prod_equiv (MulAction.conjOrbitEquiv (α := G ⧸ U) g r) _ _ fun q ↦
    apply_conj_pow_minimalPeriod_conjOrbitEquiv hf Quotient.out QuotientGroup.out_eq' g r q

/-- *Conjugation invariance of {name}`Subgroup.tensorIndClassFun`.* If $`f : U \to R` is invariant
under {lean}`U`-conjugation, then {lean}`U.tensorIndClassFun f` is invariant under
{lean}`G`-conjugation. -/
theorem tensorIndClassFun_conj {R G : Type*} [CommMonoid R] [Group G]
    (U : Subgroup G) [U.FiniteIndex] {f : U → R}
    (hf : ∀ u v : U, f (v * u * v⁻¹) = f u) (g c : G) :
    U.tensorIndClassFun f (c * g * c⁻¹) = U.tensorIndClassFun f g := by
  simpa using tensorIndClassFun_inv_mul_mul U hf g c⁻¹

/-- If {lean}`f` is a class function on a finite-index subgroup $`U \le G`, then
{lean}`U.tensorIndClassFun f` is a class function on {lean}`G`. -/
theorem tensorIndClassFun_mem_classFunction {k G : Type*} [CommSemiring k] [Group G]
    (U : Subgroup G) [U.FiniteIndex] {f : U → k} (hf : f ∈ TauCeti.ClassFunction k U) :
    U.tensorIndClassFun f ∈ TauCeti.ClassFunction k G := by
  refine TauCeti.ClassFunction.mem_iff.mpr fun g c ↦ ?_
  exact tensorIndClassFun_conj U (fun u v ↦ TauCeti.ClassFunction.mem_iff.mp hf u v) g c

/-- *Normal-subgroup evaluation on {lean}`H`.* For a finite-index normal subgroup $`H \le G` and any
function $`f : H \to R`, evaluating {lean}`H.tensorIndClassFun f` at $`h : H` gives the product of
{lean}`f` over all coset conjugates $`\tilde q^{-1} h \tilde q` (with $`\tilde q` the chosen
representative {name}`Quotient.out` of $`q`). -/
theorem tensorIndClassFun_apply_of_mem_of_normal {R G : Type*} [CommMonoid R] [Group G]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] (f : H → R) (h : H) :
    H.tensorIndClassFun f h =
      letI := H.fintypeQuotientOfFiniteIndex
      ∏ q : G ⧸ H, f (MulAut.conjNormal q.out⁻¹ h) := by
  let := H.fintypeQuotientOfFiniteIndex
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers (h : G)) (G ⧸ H))
  rw [tensorIndClassFun_def]
  -- `h ∈ H` fixes every coset, so each `⟨h⟩`-orbit is a single coset, its representative.
  let qEquiv : MulAction.orbitRel.Quotient (Subgroup.zpowers (h : G)) (G ⧸ H) ≃ G ⧸ H :=
    Equiv.ofBijective Quotient.out
      ⟨fun q q' hq ↦ by rw [← Quotient.out_eq' q, ← Quotient.out_eq' q', hq], fun x ↦ by
        refine ⟨Quotient.mk'' x, ?_⟩
        obtain ⟨⟨_, k, rfl⟩, hk⟩ := MulAction.mem_orbit_iff.mp
          (Quotient.mk_out' (s₁ := MulAction.orbitRel (Subgroup.zpowers (h : G)) (G ⧸ H)) x)
        rw [← hk]
        exact TauCeti.smul_quotient_eq_self_of_mem (H.zpow_mem h.property k) x⟩
  refine Fintype.prod_equiv qEquiv _ _ fun q ↦ ?_
  have hper : Function.minimalPeriod (fun x : G ⧸ H ↦ (h : G) • x) q.out = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
      (TauCeti.smul_quotient_eq_self_of_mem h.property q.out)
  have hmk : q.out = qEquiv q := (Equiv.ofBijective_apply _ _ q).symm
  have helem :
      (⟨q.out.out⁻¹ * (h : G) ^ Function.minimalPeriod (fun x : G ⧸ H ↦ (h : G) • x) q.out *
          q.out.out, QuotientGroup.out_conj_pow_minimalPeriod_mem H (h : G) q.out⟩ : H) =
        MulAut.conjNormal q.out.out⁻¹ h := by
    apply Subtype.ext
    dsimp only
    rw [hper, pow_one, MulAut.conjNormal_apply, inv_inv]
  rw [helem, ← hmk]

end Subgroup
