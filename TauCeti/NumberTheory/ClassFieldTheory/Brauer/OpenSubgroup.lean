/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
import scripts.DocRoles

set_option doc.verso true

/-!
# The local invariant of an open subgroup of the absolute Galois group

Let $`K` be a nonarchimedean local field with separable closure $`K^s` and absolute Galois group
$`G_K`. An open subgroup $`U \le G_K` is the absolute Galois group of its fixed field $`E`, a finite
extension of $`K`, so $`H^2(U, (K^s)^x)` is the Brauer group $`\operatorname{Br} E`, and the local
invariant of $`E` gives an invariant on it. This file constructs that invariant directly on
$`H^2(U, (K^s)^x)`, inside the single Galois module $`(K^s)^x` over $`G_K`, which is the form in
which the class-formation axioms for the units of $`K^s` are stated.

Corestriction $`H^2(U, (K^s)^x) \to H^2(G_K, (K^s)^x) = \operatorname{Br} K` is bijective
({forward (full := TauCeti.ClassFieldTheory.explicitCor2_unitsCoeff_bijective)}`explicitCor2_unitsCoeff_bijective`):
read through $`G_E \simeq U`, it is corestriction of Brauer classes along $`E/K`, which preserves
the local invariant ({name}`TauCeti.ClassFieldTheory.brCor_bijective`). The *invariant of $`U`* is
therefore defined as

$`\operatorname{inv}_U = \operatorname{inv}_K \circ \operatorname{cor}_U^{G_K} : H^2(U, (K^s)^\times) \simeq_{+} \mathbb{Q}/\mathbb{Z}`

({forward (full := TauCeti.ClassFieldTheory.subgroupInvMap)}`subgroupInvMap`). It satisfies the
compatibilities that the invariant maps of a class formation are required to have:

* on a class transported from $`\operatorname{Br} L` along a $`K`-embedding $`\sigma : L \to K^s`,
  it is the local invariant of $`L`
  ({forward (full := TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2)}`subgroupInvMap_explicitMap2`);
* restriction to an open subgroup $`V \le U` multiplies the invariant by the index $`[U : V]`
  ({forward (full := TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2_subgroupInclusion)}`subgroupInvMap_explicitMap2_subgroupInclusion`,
  and
  {forward (full := TauCeti.ClassFieldTheory.subgroupInvMap_explicitRes2)}`subgroupInvMap_explicitRes2`
  for $`U = G_K`);
* corestriction from $`V` to $`U` preserves the invariant
  ({forward (full := TauCeti.ClassFieldTheory.subgroupInvMap_explicitCor2Le)}`subgroupInvMap_explicitCor2Le`);
* conjugation by $`g : G_K`, from $`U` to $`gUg^{-1}`, preserves the invariant
  ({forward (full := TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2_of_conj)}`subgroupInvMap_explicitMap2_of_conj`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.subgroupInvMap` (applied to $`K`, $`U` and a proof that $`U`
  is open): the local invariant $`H^2(U, (K^s)^\times) \simeq_{+} \mathbb{Q}/\mathbb{Z}` of an
  open subgroup $`U` of $`G_K`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.explicitCor2_unitsCoeff_bijective`: corestriction from an open
  subgroup of $`G_K` is bijective on $`H^2` of $`(K^s)^x`.
* {forward}`TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2`: the invariant of the subgroup cut
  out by a finite extension $`L/K` is the local invariant of $`L`.
* {forward}`TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2_subgroupInclusion`: restriction
  multiplies the invariant by the relative index.
* {forward}`TauCeti.ClassFieldTheory.subgroupInvMap_explicitCor2Le`: corestriction preserves the
  invariant.
* {forward}`TauCeti.ClassFieldTheory.subgroupInvMap_explicitMap2_of_conj`: conjugation preserves the
  invariant.

## Implementation notes

The subgroup $`U` is a plain {name}`Subgroup` with a proof of openness, and its finite index is an
instance argument, as for {name}`TauCeti.ContCohomology.explicitCor2`. For an {name}`OpenSubgroup`
the instance is
{name (scope := "TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex")}`OpenSubgroup.finiteIndex_toSubgroup`,
and for the subgroup $`\operatorname{Gal}(K^s/\sigma(L))` fixing the image of a $`K`-embedding it is
{name}`TauCeti.finiteIndex_fixingSubgroup_fieldRange`, so both kinds of subgroup are accepted
without transport.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §1.
* J.-P. Serre, _Local Fields_, Chapter XI, §1 and Chapter XIII, §3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- *Corestriction from an open subgroup of $`G_K` is bijective on $`H^2` of $`(K^s)^x`.* The
subgroup is the absolute Galois group of its fixed field $`E`, a finite extension of {lean}`K`, and
through this identification corestriction is corestriction of Brauer classes along $`E/K`
({name}`TauCeti.ClassFieldTheory.brCor_bijective`). -/
theorem explicitCor2_unitsCoeff_bijective (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) :
    Function.Bijective (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU) := by
  -- `U` is the subgroup fixing its fixed field `E`, which is finite over `K`.
  obtain ⟨E, _, rfl⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      FiniteDimensional K E ∧ E.val.fieldRange.fixingSubgroup = U := by
    obtain ⟨E, hE⟩ : ∃ E : IntermediateField K (SeparableClosure K), E.fixingSubgroup = U :=
      ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen U hU⟩⟩
    refine ⟨E, ?_, by rw [IntermediateField.fieldRange_val, hE]⟩
    rw [← InfiniteGalois.isOpen_iff_finite, hE]
    exact hU
  -- The canonical structure of nonarchimedean local field on `E`.
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := algebraicExtension_valuativeExtension K E
  -- Instance search for these two times out here, first trying the `IntermediateField` instance
  -- `Algebra E X` from `Algebra (SeparableClosure K) X`, so provide the canonical ones directly.
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra'
  let : Module E (SeparableClosure E) := Algebra.toModule
  -- Read through the transport `T` from `G_E` to `Gal(Kˢ/E)`, corestriction is `brCor`, and `T`
  -- is surjective, with a right inverse given by the transport the other way.
  let T := explicitMap2 (AbsoluteGaloisGroup E) (UnitsCoeff E) ↥E.val.fieldRange.fixingSubgroup
    (UnitsCoeff K) (absoluteGaloisGroupEquivFixingSubgroup K E E.val).symm.toContinuousMonoidHom
    (unitsCoeffMapSymm K E E.val) continuous_of_discreteTopology (unitsCoeffMapSymm_smul K E E.val)
  have hT : Function.RightInverse (explicitMap2 ↥E.val.fieldRange.fixingSubgroup (UnitsCoeff K)
      (AbsoluteGaloisGroup E) (UnitsCoeff E) (absoluteGaloisGroupEquivFixingSubgroup K E
          E.val).toContinuousMonoidHom
      (unitsCoeffMap K E E.val) continuous_of_discreteTopology (unitsCoeffMap_smul K E E.val)) T :=
    explicitMap2_unitsCoeffMapSymm_explicitMap2_unitsCoeffMap K E E.val
  have hcomp : explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) _ hU ∘ T =
      (unitsRepH2Equiv K).symm ∘ brCor K E E.val ∘ unitsRepH2Equiv E := by
    funext y
    simp only [Function.comp_apply, brCor_apply, AddEquiv.symm_apply_apply]
    -- The two corestrictions differ only in their proofs that the subgroup is open and of finite
    -- index.
    rfl
  have hbij :
      Function.Bijective (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) _ hU ∘ T) := by
    rw [hcomp]
    exact (unitsRepH2Equiv K).symm.bijective.comp
      ((brCor_bijective K E E.val).comp (unitsRepH2Equiv E).bijective)
  refine ⟨fun a b hab => ?_, hbij.2.of_comp⟩
  rw [← hT a, ← hT b] at hab ⊢
  exact congrArg T (hbij.1 hab)

/-- *The local invariant of an open subgroup* {lean}`U` of $`G_K`: the invariant
$`H^2(U, (K^s)^\times) \simeq_{+} \mathbb{Q}/\mathbb{Z}` obtained by corestriction to
$`\operatorname{Br} K = H^2(G_K, (K^s)^x)`, which is bijective
({name}`explicitCor2_unitsCoeff_bijective`), followed by the local invariant {lean}`invMap K`. On a
class transported from the Brauer group of a finite extension $`L/K` it is the local invariant of
$`L` ({forward}`subgroupInvMap_explicitMap2`). -/
def subgroupInvMap (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) :
    H2 U (UnitsCoeff K) ≃+ AddCircle (1 : ℚ) :=
  ((AddEquiv.ofBijective _ (explicitCor2_unitsCoeff_bijective K U hU)).trans
    (unitsRepH2Equiv K)).trans (invMap K)

/-- The invariant of an open subgroup is the local invariant of the corestriction to $`G_K`. -/
theorem subgroupInvMap_apply (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) (x : H2 U (UnitsCoeff K)) :
    subgroupInvMap K U hU x =
      invMap K (unitsRepH2Equiv K (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU x)) :=
  (rfl)

/-- *The normalization of the invariant of an open subgroup*: for a finite extension $`L/K` embedded
in $`K^s` by {lean}`σ`, a Brauer class of {lean}`L`, transported to $`H^2` of the subgroup
$`\operatorname{Gal}(K^s/\sigma(L))` of $`G_K` along $`G_L \simeq \operatorname{Gal}(K^s/\sigma(L))`
and the identification of separable closures, has the local invariant of {lean}`L` as invariant. -/
@[simp]
theorem subgroupInvMap_explicitMap2 (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    (σ : L →ₐ[K] SeparableClosure K) (y : Br L) :
    subgroupInvMap K σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ)
        (explicitMap2 (AbsoluteGaloisGroup L) (UnitsCoeff L) ↥σ.fieldRange.fixingSubgroup
          (UnitsCoeff K)
          ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm).toContinuousMonoidHom
          (unitsCoeffMapSymm K L σ) continuous_of_discreteTopology
          (unitsCoeffMapSymm_smul K L σ) ((unitsRepH2Equiv L).symm y)) =
      invMap L y := by
  rw [subgroupInvMap_apply, ← brCor_apply, invMap_brCor]

/-- *Restriction from $`G_K` multiplies the invariant by the index*:
$`\operatorname{inv}_U(\operatorname{res}(x)) = [G_K : U] \cdot \operatorname{inv}_K(x)`, since
$`\operatorname{cor} \circ \operatorname{res}` is multiplication by the index. -/
@[simp]
theorem subgroupInvMap_explicitRes2 (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))
    (x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
    subgroupInvMap K U hU (explicitRes2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U x) =
      U.index • invMap K (unitsRepH2Equiv K x) := by
  rw [subgroupInvMap_apply, explicitCor2_comp_res2, map_nsmul, map_nsmul]

section Relative

variable (U V : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex] [V.FiniteIndex]
  (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) (hV : IsOpen (V : Set (AbsoluteGaloisGroup K)))
  (hVU : V ≤ U)

/-- *Corestriction preserves the invariant*: for open subgroups $`V \le U` of $`G_K`,
$`\operatorname{inv}_U(\operatorname{cor}_V^U(y)) = \operatorname{inv}_V(y)`, by transitivity of
corestriction. -/
theorem subgroupInvMap_explicitCor2Le (y : H2 V (UnitsCoeff K)) :
    subgroupInvMap K U hU (explicitCor2Le (AbsoluteGaloisGroup K) (UnitsCoeff K) U V hVU
      (Subgroup.subgroupOf_isOpen U V hV) y) = subgroupInvMap K V hV y := by
  rw [subgroupInvMap_apply, subgroupInvMap_apply,
    explicitCor2_trans (AbsoluteGaloisGroup K) (UnitsCoeff K) U V hVU hU hV,
    AddMonoidHom.comp_apply]

/-- *Restriction multiplies the invariant by the relative index*: for open subgroups $`V \le U` of
$`G_K`, $`\operatorname{inv}_V(\operatorname{res}_U^V(x)) = [U : V] \cdot \operatorname{inv}_U(x)`.
-/
theorem subgroupInvMap_explicitMap2_subgroupInclusion (x : H2 U (UnitsCoeff K)) :
    subgroupInvMap K V hV (explicitMap2 U (UnitsCoeff K) V (UnitsCoeff K)
      (ContinuousMonoidHom.subgroupInclusion hVU) (AddMonoidHom.id _) continuous_id
      (fun _ _ => rfl) x) = V.relIndex U • subgroupInvMap K U hU x := by
  rw [← subgroupInvMap_explicitCor2Le K U V hU hV hVU,
    explicitCor2Le_explicitMap2_subgroupInclusion, map_nsmul]

end Relative

/-- *Conjugation preserves the invariant*: for $`g : G_K`, an open subgroup {lean}`U` and its
conjugate $`V = gUg^{-1}`, the class $`(g)_* x \in H^2(V, (K^s)^\times)` of the compatible pair of
$`\kappa : V \to U`, $`v \mapsto g^{-1} v g`, and the action {lean}`f` of {lean}`g` on $`(K^s)^x`
has the invariant of {lean}`x`, because corestriction to $`G_K` does not see the conjugation
({name}`TauCeti.ContCohomology.explicitCor2_explicitMap2_of_conj`). -/
theorem subgroupInvMap_explicitMap2_of_conj (U V : Subgroup (AbsoluteGaloisGroup K))
    [U.FiniteIndex] [V.FiniteIndex] (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) (g : AbsoluteGaloisGroup K) (κ : V →ₜ* U)
    (hκ : ∀ v : V, (κ v : AbsoluteGaloisGroup K) = g⁻¹ * v * g)
    (f : UnitsCoeff K →+ UnitsCoeff K) (hf : ∀ m : UnitsCoeff K, f m = g • m)
    (hVU : V = U.map (MulAut.conj g).toMonoidHom) (x : H2 U (UnitsCoeff K)) :
    subgroupInvMap K V hV
        (explicitMap2 U (UnitsCoeff K) V (UnitsCoeff K) κ f continuous_of_discreteTopology
          (fun v m => by
            simp only [hf, Subgroup.smul_def, hκ, smul_smul, mul_assoc, mul_inv_cancel_left]) x) =
      subgroupInvMap K U hU x := by
  rw [subgroupInvMap_apply, subgroupInvMap_apply,
    explicitCor2_explicitMap2_of_conj U V (UnitsCoeff K) g κ hκ f hf hVU hU hV]

end TauCeti.ClassFieldTheory
