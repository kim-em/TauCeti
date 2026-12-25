/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteExistence
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.UnitFiltration
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous existence theorem on the finite ideles

For a number field $`K` and a continuous homomorphism $`\theta \colon \mathbb{A}_{K,f}^\times \to C`
into a $`T_1` space $`C` with a group structure that vanishes on the principal finite ideles
$`K^\times`, there exists a unique continuous homomorphism $`\mu \colon G_K^{\mathrm{ab}} \to C`
such that $`\mu \circ \operatorname{Art}_K = \theta`
({forward}`TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`).

This lifts the open-kernel existence theorem
({name}`TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`) from discrete
targets to arbitrary $`T_1` targets, and requires neither {name}`IsTopologicalGroup` $`C` nor that
$`K` be totally complex.

## Proof

1. *Open-subgroup basis at $`1` in $`\mathbb{A}_{K,f}^\times`*: $`\mathbb{A}_{K,f}^\times` is a
   nonarchimedean group ({name}`IsDedekindDomain.FiniteAdeleRing.instNonarchimedeanGroupUnits`), so
   every neighbourhood of $`1` contains an open subgroup.
2. *Kernel containment*
   ({forward (full := TauCeti.ClassFieldTheory.coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding)}`coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding`):
   for any open subgroup $`U` of $`\mathbb{A}_{K,f}^\times`, applying
   {name (full := TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker)}`exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`
   to the quotient by $`K^\times \cdot U` places $`\ker \operatorname{Art}_K` inside
   $`K^\times \cdot U`. Varying $`U` over the open-subgroup basis yields
   $`\ker \operatorname{Art}_K \subseteq \operatorname{closure}(K^\times)`. Since $`C` is $`T_1`,
   $`\ker \theta = \theta^{-1}(\{1\})` is closed and contains $`K^\times`, hence contains
   $`\ker \operatorname{Art}_K`.
3. *Compact slice and continuity*: by
   {name (full := TauCeti.ClassFieldTheory.exists_isCompact_surjOn_finiteIdeleArtinMap)}`exists_isCompact_surjOn_finiteIdeleArtinMap`,
   $`\operatorname{Art}_K` maps a compact subset $`S \subseteq \mathbb{A}_{K,f}^\times` continuously
   onto the Hausdorff group $`G_K^{\mathrm{ab}}` (in particular,
   {name (full := TauCeti.ClassFieldTheory.surjective_finiteIdeleArtinMap)}`surjective_finiteIdeleArtinMap`).
   A continuous surjection from a compact space to a Hausdorff space is a closed map, hence a
   quotient map, which transfers continuity of $`\theta` on $`S` to the unique factor $`\mu` on
   $`G_K^{\mathrm{ab}}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding`:
  the kernel of $`\operatorname{finiteIdeleArtinMap}(K)` lies in the closure of the principal finite
  ideles.
* {forward}`TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`: every
  continuous homomorphism $`\theta \colon \mathbb{A}_{K,f}^\times \to C` into a $`T_1` space with
  group structure, trivial on $`K^\times`, factors uniquely through
  $`\operatorname{finiteIdeleArtinMap}(K)` via a continuous homomorphism
  $`\mu \colon G_K^{\mathrm{ab}} \to C`.

## Provenance

Follows the source's Artin-map existence theorem in
[src/Lib/ClassField/Global/ExistenceTheorem.lean][ExistenceTheorem] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to arbitrary number fields $`K` (dropping the
totally-complex assumption) and to arbitrary {name}`Group` $`C` with {name}`TopologicalSpace` $`C`
and {name}`T1Space` $`C` (dropping {name}`IsTopologicalGroup` $`C`), proved directly on Tau Ceti's
global class formation and open-kernel existence theorem.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §5.
* J. Tate, _Global class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.

[ExistenceTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/ExistenceTheorem.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Topology
open scoped RestrictedProduct

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- *Kernel of the finite-idele Artin map.* Every finite idele killed by
{lean}`finiteIdeleArtinMap K` lies in the closure of the principal finite ideles $`K^\times`. -/
theorem coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding :
    ((finiteIdeleArtinMap K).ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆
      closure ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :
        Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  intro a ha
  rw [mem_closure_iff_nhds]
  intro W hW
  have hW1 : (a * ·) ⁻¹' W ∈ 𝓝 (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    have hcont : Tendsto (fun u : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ a * u) (𝓝 1) (𝓝 a) := by
      simpa only [mul_one] using ((continuous_const_mul a).continuousAt (x := 1)).tendsto
    exact hcont hW
  obtain ⟨U, hU_sub⟩ := NonarchimedeanGroup.is_nonarchimedean _ hW1
  set P := (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range
  set H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ := P ⊔ U.toSubgroup
  have hH_open : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono le_sup_right U.isOpen
  set q := QuotientGroup.mk' H with hq_def
  have hq_ker : IsOpen (q.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [hq_def, QuotientGroup.ker_mk']
    exact hH_open
  have hq_triv (x : Kˣ) : q (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨x, rfl⟩)
  obtain ⟨μ, -, hμ⟩ := exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker q hq_triv hq_ker
  have haH : a ∈ H := by
    rw [← QuotientGroup.ker_mk' H, ← hq_def, MonoidHom.mem_ker, ← hμ, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp (SetLike.mem_coe.mp ha), map_one]
  obtain ⟨p, hp, u, hu, hpu⟩ := Subgroup.mem_sup.mp haH
  refine ⟨p, ?_, hp⟩
  have hpu_inv : p = a * u⁻¹ := eq_mul_inv_of_mul_eq hpu
  rw [hpu_inv]
  exact hU_sub (U.toSubgroup.inv_mem hu)

/-- *Continuous existence theorem on the finite ideles.* For any number field {lean}`K`, any group
{lean}`C` equipped with a $`T_1` topology, and any continuous homomorphism
$`\theta \colon \mathbb{A}_{K,f}^\times \to C` trivial on $`K^\times`, there exists a unique
continuous homomorphism $`\mu \colon G_K^{\mathrm{ab}} \to C` satisfying
$`\mu \circ \operatorname{Art}_K = \theta`. -/
theorem existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    {C : Type*} [Group C] [TopologicalSpace C] [T1Space C]
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C) (hθ_cont : Continuous θ)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    ∃! μ : Field.absoluteGaloisGroupAbelianization K →* C,
      Continuous μ ∧ μ.comp (finiteIdeleArtinMap K) = θ := by
  obtain ⟨S, hS_compact, hS_surj⟩ := exists_isCompact_surjOn_finiteIdeleArtinMap K
  have hsurj : Function.Surjective (finiteIdeleArtinMap K) := surjective_finiteIdeleArtinMap K
  have hker_closed : IsClosed (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hθ_cont
  have hker : (finiteIdeleArtinMap K).ker ≤ θ.ker := by
    intro a ha
    have hP : ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :
        Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆ (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
      rintro _ ⟨x, rfl⟩
      exact SetLike.mem_coe.mpr (MonoidHom.mem_ker.mpr (hθ x))
    exact closure_minimal hP hker_closed
      (coe_ker_finiteIdeleArtinMap_subset_closure_range_unitEmbedding ha)
  let μ : Field.absoluteGaloisGroupAbelianization K →* C :=
    (finiteIdeleArtinMap K).liftOfSurjective hsurj ⟨θ, hker⟩
  have hμ_comp : μ.comp (finiteIdeleArtinMap K) = θ :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  have hμ_cont : Continuous μ := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
    let f : S → Field.absoluteGaloisGroupAbelianization K := S.domRestrict (finiteIdeleArtinMap K)
    have hf_cont : Continuous f := (continuous_finiteIdeleArtinMap K).comp continuous_subtypeVal
    have hf_surj : Function.Surjective f := Set.surjOn_iff_surjective.mp hS_surj
    have hf_quot : Topology.IsQuotientMap f := hf_cont.isClosedMap.isQuotientMap hf_cont hf_surj
    rw [hf_quot.continuous_iff]
    have hcomp : μ ∘ f = θ ∘ Subtype.val := funext fun x ↦ by
      simpa only [Function.comp_apply, MonoidHom.comp_apply, f, Set.domRestrict_apply] using
        DFunLike.congr_fun hμ_comp x.val
    rw [hcomp]
    exact hθ_cont.comp continuous_subtypeVal
  refine ⟨μ, ⟨hμ_cont, hμ_comp⟩, fun μ' ⟨_, hμ'⟩ ↦ ?_⟩
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj g
  exact (DFunLike.congr_fun hμ' a).trans (DFunLike.congr_fun hμ_comp a).symm

end TauCeti.ClassFieldTheory
