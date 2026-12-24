/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Completion.Congr
public import TauCeti.FieldTheory.FunctionField.Place.Extension.LocalRamificationGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The decomposition group acts on the completion

Let $`F' / F` be an extension of fields, $`k` a subfield of $`F`, and $`P` a place of $`F' / k`. An
element $`\sigma` of the decomposition group of $`P` preserves the valuation of $`P`, so it extends
by continuity to an automorphism of the completion $`F'_P` preserving the completed valuation ring
$`\hat{\mathcal{O}}_P`. This gives a homomorphism

{forward}`Place.completionDecompositionHom` $`F` $`P`, a monoid homomorphism from $`G_Z(P)` to
$`G_Z(\hat{P})`

from the decomposition group of $`P` to the decomposition group of the completed valuation ring
in $`\operatorname{Aut}_k(F'_P)`. It is injective, since $`F'` is dense in $`F'_P`.

The lower ramification groups do not change under completion: $`\sigma` lies in $`G_i(P)` exactly
when its extension acts trivially on $`\hat{\mathcal{O}}_P / \hat{\mathfrak{m}}^{i + 1}`, that is,
when the extension lies in the $`i`-th ramification group of the action on the complete discrete
valuation ring $`\hat{\mathcal{O}}_P`. Indeed, $`\mathcal{O}_P \to \hat{\mathcal{O}}_P` induces
isomorphisms $`\mathcal{O}_P / \mathfrak{m}^n \simeq \hat{\mathcal{O}}_P / \hat{\mathfrak{m}}^n`, so
the two congruence conditions agree.

## Main definitions

* {forward}`TauCeti.Place.completionDecompositionHom`: the action of the decomposition group of $`P`
  on the completion at $`P`, as a homomorphism into the decomposition group of the completed
  valuation ring.

## Main results

* {forward}`TauCeti.Place.completionDecompositionHom_completionEmbedding`: the action extends that
  of the decomposition group on $`F'`.
* {forward}`TauCeti.Place.completionDecompositionHom_injective`: the action is faithful.
* {forward}`TauCeti.Place.ramificationGroup_eq_comap_completionDecompositionHom`: *the ramification
  groups of $`P` are those of the complete discrete valuation ring $`\hat{\mathcal{O}}_P`*, pulled
  back along
  {forward (full := TauCeti.Place.completionDecompositionHom)}`completionDecompositionHom`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Definition 3.8.4.
* J.-P. Serre, _Local Fields_, Chapter II, Section 3 and Chapter IV, Section 1.
-/

public section

namespace TauCeti

namespace Place

variable {k F F' : Type*} [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable (F) (P : Place k F')

/-- *The action of the decomposition group on the completion*: an element of the decomposition group
of {lean}`P` extends by continuity to an automorphism of the completion at {lean}`P` that preserves
the completed valuation ring. -/
noncomputable def completionDecompositionHom :
    P.integers.decompositionSubgroup F →* P.completionPlace.integers.decompositionSubgroup k where
  toFun g := ⟨completionCongr P P ((g : F' ≃ₐ[F] F').restrictScalars k)
      (valuation_decompositionSubgroup_apply F P g),
    completionCongr_mem_decompositionSubgroup _ _⟩
  -- Restricting scalars leaves the underlying equivalence unchanged, so the identity case is
  -- definitionally the `AlgEquiv.refl` case of `completionCongr_refl`.
  map_one' := Subtype.ext <| AlgEquiv.ext fun x ↦ DFunLike.congr_fun (completionCongr_refl P) x
  -- Multiplication of algebra equivalences is reverse composition, also after restricting scalars.
  map_mul' g h := Subtype.ext <| AlgEquiv.ext fun x ↦ (DFunLike.congr_fun
    (completionCongr_trans (P := P) (Q := P) (R := P)
      (σ := ((h : F' ≃ₐ[F] F').restrictScalars k))
      (τ := ((g : F' ≃ₐ[F] F').restrictScalars k))
      (valuation_decompositionSubgroup_apply F P h)
      (valuation_decompositionSubgroup_apply F P g))
    x).symm

variable {F P}

/-- An element of the decomposition group acts on the completion by {name}`completionCongr`. -/
theorem coe_completionDecompositionHom (g : P.integers.decompositionSubgroup F) :
    (completionDecompositionHom F P g : P.Completion ≃ₐ[k] P.Completion) =
      completionCongr P P ((g : F' ≃ₐ[F] F').restrictScalars k)
        (valuation_decompositionSubgroup_apply F P g) := by
  -- This holds by definition of `completionDecompositionHom`.
  rfl

/-- The action of the decomposition group on the completion extends its action on {lean}`F'`. -/
@[simp]
theorem completionDecompositionHom_completionEmbedding (g : P.integers.decompositionSubgroup F)
    (x : F') :
    (completionDecompositionHom F P g : P.Completion ≃ₐ[k] P.Completion)
        (P.completionEmbedding x) =
      P.completionEmbedding ((g : F' ≃ₐ[F] F') x) := by
  rw [coe_completionDecompositionHom]
  exact completionCongr_completionEmbedding (σ := (g : F' ≃ₐ[F] F').restrictScalars k)
    (valuation_decompositionSubgroup_apply F P g) x

/-- The action of the decomposition group on the completion is continuous. -/
theorem continuous_completionDecompositionHom (g : P.integers.decompositionSubgroup F) :
    Continuous (completionDecompositionHom F P g : P.Completion ≃ₐ[k] P.Completion) := by
  rw [coe_completionDecompositionHom]
  exact continuous_completionCongr _

/-- On the completed valuation ring, the action of the decomposition group extends its action on
the valuation ring of {lean}`P`. -/
theorem completionDecompositionHom_smul_completionIntegersEmbedding
    (g : P.integers.decompositionSubgroup F) (x : P.integers) :
    completionDecompositionHom F P g • P.completionIntegersEmbedding x =
      P.completionIntegersEmbedding (g • x) := by
  ext
  rw [ValuationSubring.coe_decompositionSubgroup_smul, completionIntegersEmbedding_apply,
    completionIntegersEmbedding_apply, completionDecompositionHom_completionEmbedding,
    ValuationSubring.coe_decompositionSubgroup_smul]

variable (F P) in
/-- The decomposition group of {lean}`P` acts faithfully on the completion at {lean}`P`. -/
theorem completionDecompositionHom_injective :
    Function.Injective (completionDecompositionHom F P) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  ext x
  have h := congrArg (fun τ : P.completionPlace.integers.decompositionSubgroup k ↦
    (τ : P.Completion ≃ₐ[k] P.Completion) (P.completionEmbedding x)) hg
  simp only [completionDecompositionHom_completionEmbedding, OneMemClass.coe_one,
    AlgEquiv.one_apply] at h
  exact P.completionEmbedding.injective h

variable (F P) in
/-- *The ramification groups do not change under completion.* The {lean}`i`-th ramification group of
{lean}`P` is the preimage, under the action on the completion, of the {lean}`i`-th ramification
group of the action on the complete discrete valuation ring $`\hat{\mathcal{O}}_P`. -/
theorem ramificationGroup_eq_comap_completionDecompositionHom (i : ℕ) :
    ramificationGroup F P i =
      (IsLocalRing.ramificationGroup (P.completionPlace.integers.decompositionSubgroup k)
        P.completionPlace.integers i).comap (completionDecompositionHom F P) := by
  rw [ramificationGroup_def]
  refine IsLocalRing.ramificationGroup_eq_comap_of_comap_maximalIdeal_pow _
    P.completionIntegersEmbedding.toRingHom
    (fun g x ↦ (completionDecompositionHom_smul_completionIntegersEmbedding g x).symm)
    (fun n ↦ ?_) (fun n y ↦ ?_) i
  · ext x
    rw [Ideal.mem_comap, mem_maximalIdeal_pow_iff_coe_mem_filtration,
      mem_maximalIdeal_pow_iff_coe_mem_filtration, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      completionIntegersEmbedding_apply, completionEmbedding_mem_filtration_iff]
  · -- approximate `y` to order `n` by a function in the valuation ring of `P`
    obtain ⟨x, hx⟩ := P.exists_filtration_sub_completionEmbedding_mem n
      ⟨y, P.completionPlace.mem_filtration_zero_iff.mpr y.property⟩
    refine ⟨⟨x, P.mem_filtration_zero_iff.mp x.property⟩, ?_⟩
    rw [mem_maximalIdeal_pow_iff_coe_mem_filtration, AddSubgroupClass.coe_sub,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, completionIntegersEmbedding_apply]
    exact hx

end Place

end TauCeti
