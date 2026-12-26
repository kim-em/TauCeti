/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation-invariant classes in $`H^1` with trivial coefficients

Let $`N` be a normal subgroup of a topological group $`G` and $`M` a topological $`G`-module on
which $`G` acts trivially. Then $`H^1(N, M)` is the group of continuous homomorphisms $`N \to M`
({name}`TauCeti.ContCohomology.H1EquivOfSmulEqSelf`), and $`G` acts on it through conjugation on
$`N`. The invariant classes $`H^1(N, M)^G` are the continuous homomorphisms $`N \to M` that are
constant on the conjugacy classes of $`G` in $`N`
({forward (full := TauCeti.ContCohomology.mem_H1ConjInvariants_iff_of_smul_eq_self)}`mem_H1ConjInvariants_iff_of_smul_eq_self`).

When $`M` is killed by $`p`, for instance $`M = \mathbb{F}_p`, such a homomorphism kills the $`p`-th
powers as well as the commutators $`[N, G]`. If moreover $`M` is a {name}`T1Space`, so that the
kernel of a continuous homomorphism into $`M` is closed, the homomorphism factors through the
quotient $`N / N^p[N, G]` of $`N` by the trace $`\overline{N^p[N, G]} \cap N` on $`N`
({name}`Subgroup.subgroupOf`) of the closed subgroup $`\overline{N^p[N, G]}` of $`G`
({name}`TauCeti.pLowerCentralStep`; it need not lie in $`N` unless $`N` is closed, and here
$`N / N^p[N, G]` denotes the quotient of $`N` by that trace), and conversely.
Hence $`H^1(N, M)^G \simeq \operatorname{Hom}_{\mathrm{cont}}(N / N^p[N, G], M)`
({forward (full := TauCeti.ContCohomology.H1ConjInvariantsEquivOfSmulEqSelf)}`H1ConjInvariantsEquivOfSmulEqSelf`),
for a normal subgroup $`N` and a {name}`T1Space` $`M` killed by $`p`. For $`M = \mathbb{F}_p` the
right-hand side is the continuous $`\mathbb{F}_p`-dual of $`N / N^p[N, G]`; for a profinite group
$`G` its dimension is the topological generator rank of that quotient, which is worked out in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ProP.InvariantDual`.

The invariant classes are the domain of the transgression in the five-term exact sequence of a group
extension $`1 \to N \to G \to G / N \to 1`. For a minimal presentation $`1 \to R \to F \to G \to 1`
of a pro-$`p` group by a free pro-$`p` group, the transgression is an isomorphism, and the
identification
$`H^1(R, \mathbb{F}_p)^F \simeq \operatorname{Hom}_{\mathrm{cont}}(R / R^p[R, F], \mathbb{F}_p)` is
what lets $`H^2(G, \mathbb{F}_p)` count the generators of $`R` as a closed normal subgroup of $`F`.

## Main results

* {forward}`TauCeti.ContCohomology.mem_H1ConjInvariants_iff_of_smul_eq_self`: for trivial
  coefficients, a class in $`H^1(N, M)` is conjugation-invariant exactly when the continuous
  homomorphism $`N \to M` it represents is constant on the conjugacy classes of $`G` in $`N`; in
  particular every class is invariant when $`N` is central
  ({forward (full := TauCeti.ContCohomology.mem_H1ConjInvariants_of_smul_eq_self_of_le_center)}`mem_H1ConjInvariants_of_smul_eq_self_of_le_center`).
* {forward}`TauCeti.ContCohomology.mem_range_explicitResConj1_iff_exists_extension`: an invariant
  character of $`N` is a restriction from $`H^1(G, M)` exactly when it extends to a continuous
  character of $`G`.
* {forward}`TauCeti.ContCohomology.H1ConjInvariantsEquivOfSmulEqSelf`: for trivial {name}`T1Space`
  coefficients killed by $`p` and a normal subgroup $`N`, $`H^1(N, M)^G` is the group of continuous
  homomorphisms $`N / N^p[N, G] \to M`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, (3.9.5).
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), §1.4.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Subgroup G} [N.Normal] (htriv : ∀ (g : G) (m : M), g • m = m)

include htriv

/-! ### Invariant classes as conjugation-invariant homomorphisms -/

/-- For trivial coefficients, the class of a continuous $`1`-cocycle on {lean}`N` is
conjugation-invariant exactly when the cocycle is constant on the conjugacy classes of {lean}`G` in
{lean}`N`. -/
theorem mk_mem_H1ConjInvariants_iff_of_smul_eq_self {c : Z1 N M} :
    (c : H1 N M) ∈ H1ConjInvariants G M N ↔
      ∀ (g : G) (n : N), (c : N → M) (MulAut.conjNormal g n) = (c : N → M) n := by
  simp only [mem_H1ConjInvariants_iff, explicitConj1_apply_eq_smul, smul_mk, H1pi_eq_iff,
    B1_eq_bot_of_smul_eq_self (fun (n : N) (m : M) ↦ htriv n m), AddSubgroup.mem_bot,
    sub_eq_zero, funext_iff, cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, htriv,
    Subgroup.inverseConjugationHom_apply_eq_conjNormal_inv]
  refine ⟨fun h g n ↦ ?_, fun h g n ↦ h g⁻¹ n⟩
  simpa only [inv_inv] using h g⁻¹ n

/-- For trivial coefficients, a class in $`H^1(N, M)` is conjugation-invariant exactly when the
continuous homomorphism $`N \to M` it represents is constant on the conjugacy classes of {lean}`G`
in {lean}`N`. -/
theorem mem_H1ConjInvariants_iff_of_smul_eq_self {x : H1 N M} :
    x ∈ H1ConjInvariants G M N ↔ ∀ (g : G) (n : N),
      Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) x)
          (MulAut.conjNormal g n) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) x) n := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [mk_mem_H1ConjInvariants_iff_of_smul_eq_self htriv]
    simp only [H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply, EmbeddingLike.apply_eq_iff_eq]

/-- For trivial coefficients, every class in $`H^1(N, M)` is conjugation-invariant when {lean}`N` is
central in {lean}`G`, for instance when {lean}`G` is commutative: conjugation by {lean}`G` fixes
{lean}`N` pointwise. -/
theorem mem_H1ConjInvariants_of_smul_eq_self_of_le_center (hN : N ≤ Subgroup.center G)
    (x : H1 N M) : x ∈ H1ConjInvariants G M N :=
  (mem_H1ConjInvariants_iff_of_smul_eq_self htriv).2 fun g n ↦ congrArg _ <| Subtype.ext <| by
    rw [MulAut.conjNormal_apply, Subgroup.mem_center_iff.1 (hN n.property) g,
      mul_inv_cancel_right]

/-- *Restrictions are the extendable characters.* For trivial coefficients, a conjugation-invariant
class of $`H^1(N, M)`, that is an invariant continuous character $`\chi : N \to M`, is a restriction
from $`H^1(G, M)` exactly when $`\chi` is the restriction of a continuous character $`G \to M`. -/
theorem mem_range_explicitResConj1_iff_exists_extension (y : H1ConjInvariants G M N) :
    y ∈ (explicitResConj1 G M N).range ↔
      ∃ ψ : G →ₜ* Multiplicative M, ψ.comp (ContinuousMonoidHom.subgroupSubtype N) =
        Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Additive.toMul (H1EquivOfSmulEqSelf htriv x), by
      rw [coe_explicitResConj1, H1EquivOfSmulEqSelf_explicitRes1 htriv]⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨(H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul ψ), Subtype.ext ?_⟩
    apply (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)).injective
    apply Additive.toMul.injective
    rw [coe_explicitResConj1, H1EquivOfSmulEqSelf_explicitRes1 htriv, AddEquiv.apply_symm_apply]
    exact hψ

/-! ### Coefficients killed by $`p`: characters of $`N / N^p[N, G]` -/

section Quotient

variable (p : ℕ) [T1Space M] (hpM : ∀ m : M, p • m = 0)
include hpM

/-- For {name}`T1Space` coefficients killed by {lean}`p`, the continuous homomorphism $`N \to M`
representing a conjugation-invariant class kills $`N^p[N, G]`: its kernel is closed, so the
characteristic property of {name}`pLowerCentralStep` applies. -/
theorem pLowerCentralStep_subgroupOf_le_ker_of_mem_H1ConjInvariants {x : H1 N M}
    (hx : x ∈ H1ConjInvariants G M N) :
    (pLowerCentralStep p N).subgroupOf N ≤
      (Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) x)).ker := by
  set φ : N →ₜ* Multiplicative M :=
    Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) x)
  have : T1Space (Multiplicative M) := ‹T1Space M›
  have hker : IsClosed ((φ.ker : Subgroup N) : Set N) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage φ.continuous
  have hA : ∀ a : Multiplicative M, a ^ p = 1 := fun a ↦ by
    rw [← ofAdd_toAdd a, ← ofAdd_nsmul, hpM, ofAdd_zero]
  exact (pLowerCentralStep_subgroupOf_le_ker_iff φ.toMonoidHom hker).mpr
    ⟨fun n ↦ hA _, fun g n ↦ (mem_H1ConjInvariants_iff_of_smul_eq_self htriv).mp hx g n⟩

/-- *Conjugation-invariant classes as characters of $`N / N^p[N, G]`.* For a normal subgroup
{lean}`N` of {lean}`G` and {name}`T1Space` coefficients {lean}`M` with trivial {lean}`G`-action
killed by {lean}`p`, the {lean}`G`-invariant classes in $`H^1(N, M)` are the continuous
homomorphisms $`N / N^p[N, G] \to M`. A class is sent to the character of the quotient induced by
the continuous homomorphism $`N \to M` it represents. -/
noncomputable def H1ConjInvariantsEquivOfSmulEqSelf :
    H1ConjInvariants G M N ≃+
      Additive ((N ⧸ (pLowerCentralStep p N).subgroupOf N) →ₜ* Multiplicative M) where
  toFun x := Additive.ofMul (ContinuousMonoidHom.quotientLift
    (Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) x.val)) _
    (pLowerCentralStep_subgroupOf_le_ker_of_mem_H1ConjInvariants htriv p hpM x.property))
  invFun ψ := ⟨(H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)).symm
      (Additive.ofMul ((Additive.toMul ψ).comp (Subgroup.quotientMkContinuousMonoidHom _))),
    (mem_H1ConjInvariants_iff_of_smul_eq_self htriv).mpr fun g n ↦ by
      simp only [AddEquiv.apply_symm_apply, toMul_ofMul, ContinuousMonoidHom.comp_toFun,
        Subgroup.quotientMkContinuousMonoidHom_apply, mk_conjNormal_eq]⟩
  left_inv x := Subtype.ext <| by
    simp only [toMul_ofMul, ContinuousMonoidHom.quotientLift_comp_quotientMk, ofMul_toMul,
      AddEquiv.symm_apply_apply]
  right_inv ψ := Additive.toMul.injective <| by
    simp only [toMul_ofMul, AddEquiv.apply_symm_apply]
    exact (ContinuousMonoidHom.quotientLift_unique _ _ _ _ (fun n ↦ by simp)).symm
  map_add' x y := Additive.toMul.injective <| by
    ext q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [toMul_ofMul, toMul_add, mul_apply,
      ContinuousMonoidHom.quotientLift_mk, AddSubgroup.coe_add, map_add]

/-- The character of $`N / N^p[N, G]` attached to a conjugation-invariant class takes, at the class
of {lean}`n`, the value at {lean}`n` of the continuous homomorphism $`N \to M` representing the
class. -/
@[simp]
theorem H1ConjInvariantsEquivOfSmulEqSelf_apply_mk (x : H1ConjInvariants G M N) (n : N) :
    Additive.toMul (H1ConjInvariantsEquivOfSmulEqSelf htriv p hpM x)
        (n : N ⧸ (pLowerCentralStep p N).subgroupOf N) =
      Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) x.val) n := by
  rw [H1ConjInvariantsEquivOfSmulEqSelf]
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, toMul_ofMul, ContinuousMonoidHom.quotientLift_mk]

/-- The conjugation-invariant class attached to a character {lean}`ψ` of $`N / N^p[N, G]` is
represented by the composite of {lean}`ψ` with the quotient map. -/
@[simp]
theorem H1ConjInvariantsEquivOfSmulEqSelf_symm_apply_coe
    (ψ : Additive ((N ⧸ (pLowerCentralStep p N).subgroupOf N) →ₜ* Multiplicative M)) :
    ((H1ConjInvariantsEquivOfSmulEqSelf htriv p hpM).symm ψ : H1 N M) =
      (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)).symm
        (Additive.ofMul ((Additive.toMul ψ).comp (Subgroup.quotientMkContinuousMonoidHom _))) := by
  rw [H1ConjInvariantsEquivOfSmulEqSelf]
  simp only [AddEquiv.symm_mk, AddEquiv.coe_mk, Equiv.coe_fn_symm_mk]

end Quotient

end TauCeti.ContCohomology
