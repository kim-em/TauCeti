/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.CohomologicalUnit
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Iso
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Cohomology
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
-- Private: the limit constructions, the inductive gauge step, and projective dual extensions are
-- implementation details of the strictification proofs and do not appear in exported signatures.
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Limit
import TauCeti.Algebra.Homology.AInfinity.Algebra.Limit
import TauCeti.Algebra.Homology.AInfinity.Algebra.Strictification.UnitKilling
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit strictification for $`A_\infty` algebras

Every strict unit of an $`A_\infty` algebra is a cohomological unit, and cohomological unitality is
invariant under $`A_\infty` quasi-isomorphism. Over a field, every cohomologically unital
$`A_\infty` algebra is quasi-isomorphic to a strictly unital minimal $`A_\infty` algebra on its
cohomology.

1. *Minimal unit strictification along a degree-zero retraction*
   ({forward (full := TauCeti.AInfinityAlgebra.IsMinimal.exists_strictUnit_isIso_of_mem_dualPiece)}`IsMinimal.exists_strictUnit_isIso_of_mem_dualPiece`),
   over any commutative ring $`R`. Given a minimal $`A_\infty` algebra $`\mathcal{A}`, a
   cohomological unit $`e`, and $`\pi` in the degree-zero dual piece of the grading of
   $`\mathcal{A}` with $`\pi e = 1`, iterating
   {name (full := TauCeti.AInfinityAlgebra.IsMinimal.exists_killsUnitUpTo_isIso_of_mem_dualPiece)}`IsMinimal.exists_killsUnitUpTo_isIso_of_mem_dualPiece`
   and passing to {name (full := TauCeti.AInfinityAlgebra.limit)}`AInfinityAlgebra.limit` and
   {name (full := TauCeti.AInfinityHom.limit)}`AInfinityHom.limit` yields a minimal $`A_\infty`
   structure $`\mathcal{A}'` with the same grading and $`m_2` for which $`e` is a strict unit, and
   an $`A_\infty` isomorphism $`f : \mathcal{A}' \longrightarrow \mathcal{A}` with $`f_1 = id`.
2. *Passage to a field and homological transfer*
   ({forward (full := TauCeti.AInfinityAlgebra.IsMinimal.exists_strictUnit_isIso)}`IsMinimal.exists_strictUnit_isIso`
   and
   {forward (full := TauCeti.AInfinityAlgebra.CohomologicalUnit.exists_strictUnit_minimalModel)}`CohomologicalUnit.exists_strictUnit_minimalModel`).
   Over a field $`K`, if $`e = 0` on a minimal algebra then $`0` is already a strict unit
   ({name (full := TauCeti.AInfinityAlgebra.IsMinimal.strictUnit_zero_of_cohomologicalUnit_zero)}`IsMinimal.strictUnit_zero_of_cohomologicalUnit_zero`);
   if $`e \ne 0`, {name}`Module.Projective.exists_dual_eq_one` on the degree-zero piece supplies
   $`\pi`. Strictifying the minimal model of $`\mathcal{A}` on $`H\cdot(\mathcal{A})` then produces
   a strictly unital minimal model $`\mathcal{H}` with quasi-isomorphisms
   $`i : \mathcal{H} \longrightarrow \mathcal{A}` and $`p : \mathcal{A} \longrightarrow \mathcal{H}`
   satisfying $`p \circ i = id`.

## Main results

* {forward}`TauCeti.AInfinityAlgebra.IsMinimal.strictUnit_iff_taylor_of_tprod_eq_zero`: on a minimal
  $`A_\infty` algebra, strict units are cohomological units killed by
  {name}`TauCeti.AInfinityAlgebra.taylor` in arities $`k \ne 2`.
* {forward}`TauCeti.AInfinityAlgebra.IsMinimal.exists_strictUnit_isIso_of_mem_dualPiece` and
  {forward}`TauCeti.AInfinityAlgebra.IsMinimal.exists_strictUnit_isIso`: minimal unit
  strictification.
* {forward}`TauCeti.AInfinityAlgebra.CohomologicalUnit.exists_strictUnit_minimalModel`: unit
  strictification on cohomology.
* {forward}`TauCeti.AInfinityAlgebra.cohomologicallyUnital_iff_exists_strictUnit_isQuasiIso` and
  {forward}`TauCeti.AInfinityAlgebra.cohomologicallyUnital_iff_exists_strictUnit_isQuasiIso_to`:
  equivalence of cohomological unitality with existence of a quasi-isomorphism from or to a strictly
  unital $`A_\infty` algebra.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Homology Homotopy Appl. 3 (2001),
  1--35, Sections 3.1, 3.3, and 3.6.
* K. Lefèvre-Hasegawa, _Sur les $`A_\infty`-catégories_, Ph.D. thesis, Université Paris 7 (2003),
  Theorem 3.2.1.1 and Corollary 3.2.1.2. The theorem credits A. Lazarev and P. Seidel with
  independent proofs of strictification for minimal algebras.
* B. Keller, _A-infinity algebras, modules and functor categories_, Proposition 2.4, cites
  Lefèvre-Hasegawa, §3.2.1.
* P. Seidel, _Fukaya Categories and Picard--Lefschetz Theory_ (2008), Chapter I, Section 2.
-/

public section

namespace TauCeti.AInfinityAlgebra

open ReducedTensorWords

universe uR uK uA

/-! ### Minimal unit strictification over a commutative ring -/

section CommRing

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

/-- On a minimal $`A_\infty` algebra, a cohomological unit {lean}`e` is a strict unit as soon as
{lean}`𝒜.taylor` vanishes on every pure tensor word of length $`k \ne 2` containing {lean}`e`. -/
theorem IsMinimal.strictUnit_of_taylor_of_tprod_eq_zero {𝒜 : AInfinityAlgebra R A}
    (h𝒜 : 𝒜.IsMinimal) {e : A} (he : 𝒜.CohomologicalUnit e)
    (h : ∀ (k : {k : ℕ // 0 < k}), k.val ≠ 2 → ∀ x : Fin k.val → A,
      (∃ r, x r = e) → 𝒜.taylor (of R A k (PiTensorProduct.tprod R x)) = 0) :
    𝒜.StrictUnit e where
  degree_zero := he.degree_zero
  binary_left := h𝒜.cohomologicalUnit_binary_left he
  binary_right := h𝒜.cohomologicalUnit_binary_right he
  higher n hn x := by
    rintro ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [m_zero, zero_apply]
    rw [𝒜.m_apply_eq_taylor_of_tprod_koszulTwist hn0]
    exact h ⟨n, hn0⟩ hn _ ⟨i, by rw [hi, 𝒜.grading.koszulTwist_apply_of_mem_zero he.degree_zero]⟩

/-- On a minimal $`A_\infty` algebra, {lean}`e` is a strict unit iff it is a cohomological unit and
{lean}`𝒜.taylor` vanishes on pure tensor words of length $`k \ne 2` containing {lean}`e`. -/
theorem IsMinimal.strictUnit_iff_taylor_of_tprod_eq_zero {𝒜 : AInfinityAlgebra R A}
    (h𝒜 : 𝒜.IsMinimal) {e : A} :
    𝒜.StrictUnit e ↔ 𝒜.CohomologicalUnit e ∧
      ∀ (k : {k : ℕ // 0 < k}), k.val ≠ 2 → ∀ x : Fin k.val → A,
        (∃ r, x r = e) → 𝒜.taylor (of R A k (PiTensorProduct.tprod R x)) = 0 :=
  ⟨fun h ↦ ⟨h.cohomologicalUnit, h.taylor_of_tprod_eq_zero⟩,
   fun ⟨he, h⟩ ↦ h𝒜.strictUnit_of_taylor_of_tprod_eq_zero he h⟩

private structure StrictificationStage (𝒜 : AInfinityAlgebra R A) (e : A) (m : ℕ) where
  alg : AInfinityAlgebra R A
  grading_eq : alg.grading = 𝒜.grading
  isMinimal : alg.IsMinimal
  m_two_eq : alg.m 2 = 𝒜.m 2
  killsUnit : alg.KillsUnitUpTo e (m + 2)
  hom : AInfinityHom alg 𝒜
  isIso_hom : hom.IsIso
  linearPart_hom : hom.linearPart = LinearMap.id

private theorem exists_strictificationStage_succ {𝒜 : AInfinityAlgebra R A} (h𝒜 : 𝒜.IsMinimal)
    {e : A} (he : 𝒜.CohomologicalUnit e) {π : Module.Dual R A} (hπ : π ∈ 𝒜.grading.dualPiece 0)
    (hπe : π e = 1) {m : ℕ} (s : StrictificationStage 𝒜 e m) :
    ∃ s' : StrictificationStage 𝒜 e (m + 1),
      (∀ z ∈ filtration R A (m + 2), s'.alg.taylor z = s.alg.taylor z) ∧
      (∀ z ∈ filtration R A (m + 1), s'.hom.taylor z = s.hom.taylor z) := by
  have he_s := h𝒜.cohomologicalUnit_of_m_two_eq s.isMinimal s.grading_eq s.m_two_eq he
  obtain ⟨𝒜', g, hG', hmin', htay', hzero', hg_filt, hg_iso, hg_lin⟩ :=
    s.isMinimal.exists_killsUnitUpTo_isIso_of_mem_dualPiece he_s (s.grading_eq.symm ▸ hπ) hπe m
      s.killsUnit
  exact ⟨⟨𝒜', hG'.trans s.grading_eq, hmin',
    (m_eq_of_taylor_eq_on_filtration hG' (by omega) htay').trans s.m_two_eq, hzero', s.hom.comp g,
    s.isIso_hom.comp hg_iso,
    by rw [AInfinityHom.linearPart_comp, hg_lin, s.linearPart_hom, LinearMap.comp_id]⟩,
    htay', fun z hz ↦ s.hom.taylor_comp_apply_of_mem_filtration_of_taylor_eq_letter hg_filt hz⟩

private noncomputable def strictificationStage {𝒜 : AInfinityAlgebra R A} (h𝒜 : 𝒜.IsMinimal)
    {e : A} (he : 𝒜.CohomologicalUnit e) {π : Module.Dual R A} (hπ : π ∈ 𝒜.grading.dualPiece 0)
    (hπe : π e = 1) : (m : ℕ) → StrictificationStage 𝒜 e m
  | 0 => ⟨𝒜, rfl, h𝒜, rfl, h𝒜.killsUnitUpTo_two e, .id 𝒜, AInfinityHom.isIso_id 𝒜,
      AInfinityHom.linearPart_id 𝒜⟩
  | m + 1 =>
    Classical.choose (exists_strictificationStage_succ h𝒜 he hπ hπe
      (strictificationStage h𝒜 he hπ hπe m))

private theorem strictificationStage_succ_spec {𝒜 : AInfinityAlgebra R A} (h𝒜 : 𝒜.IsMinimal)
    {e : A} (he : 𝒜.CohomologicalUnit e) {π : Module.Dual R A} (hπ : π ∈ 𝒜.grading.dualPiece 0)
    (hπe : π e = 1) (m : ℕ) :
    (∀ z ∈ filtration R A (m + 2),
      (strictificationStage h𝒜 he hπ hπe (m + 1)).alg.taylor z =
        (strictificationStage h𝒜 he hπ hπe m).alg.taylor z) ∧
    (∀ z ∈ filtration R A (m + 1),
      (strictificationStage h𝒜 he hπ hπe (m + 1)).hom.taylor z =
        (strictificationStage h𝒜 he hπ hπe m).hom.taylor z) := by
  rw [strictificationStage]
  exact Classical.choose_spec
    (exists_strictificationStage_succ h𝒜 he hπ hπe (strictificationStage h𝒜 he hπ hπe m))

/-- *Minimal unit strictification along a degree-zero retraction.* Given a minimal $`A_\infty`
algebra {lean}`𝒜` over {lean}`R`, a cohomological unit {lean}`e`, and
{lean}`π ∈ 𝒜.grading.dualPiece 0` with {lean}`π e = 1`, there exist a minimal $`A_\infty` structure
$`\mathcal{A}'` with the same grading and {lean}`𝒜.m 2` for which {lean}`e` is a strict unit, and an
$`A_\infty` isomorphism $`f : \mathcal{A}' \longrightarrow \mathcal{A}` with
$`f_1 = \operatorname{id}`. -/
theorem IsMinimal.exists_strictUnit_isIso_of_mem_dualPiece {𝒜 : AInfinityAlgebra R A}
    (h𝒜 : 𝒜.IsMinimal) {e : A} (he : 𝒜.CohomologicalUnit e) {π : Module.Dual R A}
    (hπ : π ∈ 𝒜.grading.dualPiece 0) (hπe : π e = 1) :
    ∃ (𝒜' : AInfinityAlgebra R A) (f : AInfinityHom 𝒜' 𝒜),
      𝒜'.grading = 𝒜.grading ∧ 𝒜'.IsMinimal ∧ 𝒜'.m 2 = 𝒜.m 2 ∧
      𝒜'.StrictUnit e ∧ f.IsIso ∧ f.linearPart = LinearMap.id := by
  let s := strictificationStage h𝒜 he hπ hπe
  have hstab_alg : ∀ m, ∀ z ∈ filtration R A m, (s (m + 1)).alg.taylor z = (s m).alg.taylor z :=
    fun m z hz ↦ (strictificationStage_succ_spec h𝒜 he hπ hπe m).1 z
      (filtration_monotone R A (by omega : m ≤ m + 2) hz)
  have hstab_hom : ∀ m, ∀ z ∈ filtration R A m, (s (m + 1)).hom.taylor z = (s m).hom.taylor z :=
    fun m z hz ↦ (strictificationStage_succ_spec h𝒜 he hπ hπe m).2 z
      (filtration_monotone R A m.le_succ hz)
  let 𝒜' := limit (fun m ↦ (s m).alg) (fun m ↦ (s m).grading_eq) hstab_alg
  have hG' : 𝒜'.grading = 𝒜.grading := limit_grading (fun m ↦ (s m).grading_eq) hstab_alg
  have hmin' : 𝒜'.IsMinimal :=
    (isMinimal_limit_iff (fun m ↦ (s m).grading_eq) hstab_alg).2 (s 1).isMinimal
  have hm2' : 𝒜'.m 2 = 𝒜.m 2 :=
    (m_limit (fun m ↦ (s m).grading_eq) hstab_alg 2).trans (s 2).m_two_eq
  have he' := h𝒜.cohomologicalUnit_of_m_two_eq hmin' hG' hm2' he
  have hstr' : 𝒜'.StrictUnit e := hmin'.strictUnit_of_taylor_of_tprod_eq_zero he' fun k hk2 x hx ↦
    (taylor_limit_apply_of_mem_filtration (fun m ↦ (s m).grading_eq) hstab_alg
      (of_mem_filtration R A (k := k) le_rfl _)).trans
      (killsUnitUpTo_iff.1 (s k.val).killsUnit k hk2 (by omega) x hx)
  have h𝒜'_eq : ∀ m, ∀ z ∈ filtration R A m, (s m).alg.taylor z = 𝒜'.taylor z :=
    fun m z hz ↦ (taylor_limit_apply_of_mem_filtration (fun m ↦ (s m).grading_eq) hstab_alg hz).symm
  let f := AInfinityHom.limit (fun m ↦ (s m).hom)
    (fun m ↦ ((s m).grading_eq).trans hG'.symm) h𝒜'_eq hstab_hom
  exact ⟨𝒜', f, hG', hmin', hm2', hstr',
    (AInfinityHom.isIso_limit_iff hstab_hom _ h𝒜'_eq).2 (s 1).isIso_hom,
    by rw [AInfinityHom.linearPart_limit hstab_hom _ h𝒜'_eq, (s 1).linearPart_hom]⟩

end CommRing

/-! ### Unit strictification over a field -/

section Field

variable {K : Type uK} {A : Type uA} [Field K] [AddCommGroup A] [Module K A]

/-- *Minimal unit strictification over a field.* Every minimal $`A_\infty` algebra {lean}`𝒜` over
{lean}`K` with a cohomological unit {lean}`e` is $`A_\infty` isomorphic, with identity linear part,
to a minimal $`A_\infty` structure $`\mathcal{A}'` with the same grading and {lean}`𝒜.m 2` for which
{lean}`e` is a strict unit. -/
theorem IsMinimal.exists_strictUnit_isIso {𝒜 : AInfinityAlgebra K A} (h𝒜 : 𝒜.IsMinimal) {e : A}
    (he : 𝒜.CohomologicalUnit e) :
    ∃ (𝒜' : AInfinityAlgebra K A) (f : AInfinityHom 𝒜' 𝒜),
      𝒜'.grading = 𝒜.grading ∧ 𝒜'.IsMinimal ∧ 𝒜'.m 2 = 𝒜.m 2 ∧
      𝒜'.StrictUnit e ∧ f.IsIso ∧ f.linearPart = LinearMap.id := by
  by_cases hne : e = 0
  · subst hne
    exact ⟨𝒜, .id 𝒜, rfl, h𝒜, rfl, h𝒜.strictUnit_zero_of_cohomologicalUnit_zero he,
      AInfinityHom.isIso_id 𝒜, AInfinityHom.linearPart_id 𝒜⟩
  · have he₀ : e ∈ 𝒜.grading.piece (-0) := by simpa only [neg_zero] using he.degree_zero
    obtain ⟨φ₀, hφ₀⟩ := Module.Projective.exists_dual_eq_one K (x := (⟨e, he₀⟩ : 𝒜.grading.piece _))
      (by simpa [← Subtype.coe_ne_coe] using hne)
    let π := (𝒜.grading.dualPieceEquiv 0).symm φ₀
    exact h𝒜.exists_strictUnit_isIso_of_mem_dualPiece he π.property
      ((𝒜.grading.dualPieceEquiv_symm_apply_coe 0 φ₀ ⟨e, he₀⟩).trans hφ₀)

/-- Every minimal cohomologically unital $`A_\infty` algebra over a field is $`A_\infty` isomorphic,
with identity linear part, to a strictly unital minimal $`A_\infty` structure with the same grading
and {lean}`𝒜.m 2`. -/
theorem IsMinimal.exists_strictUnit_isIso_of_cohomologicallyUnital {𝒜 : AInfinityAlgebra K A}
    (h𝒜 : 𝒜.IsMinimal) (hu : 𝒜.CohomologicallyUnital) :
    ∃ (e : A) (𝒜' : AInfinityAlgebra K A) (f : AInfinityHom 𝒜' 𝒜),
      𝒜'.grading = 𝒜.grading ∧ 𝒜'.IsMinimal ∧ 𝒜'.m 2 = 𝒜.m 2 ∧
      𝒜'.StrictUnit e ∧ f.IsIso ∧ f.linearPart = LinearMap.id :=
  let ⟨e, he⟩ := (cohomologicallyUnital_def 𝒜).1 hu
  let ⟨𝒜', f, h⟩ := h𝒜.exists_strictUnit_isIso he
  ⟨e, 𝒜', f, h⟩

/-- *Unit strictification on cohomology.* For an $`A_\infty` algebra {lean}`𝒜` over a field
{lean}`K` with a cohomological unit {lean}`e`, {lean}`𝒜.Cohomology` carries a minimal $`A_\infty`
structure $`\mathcal{H}` with the cohomology grading and product, strict unit
{lean}`𝒜.cohomologyClass he.cycle`, and $`A_\infty` quasi-isomorphisms
$`i : \mathcal{H} \longrightarrow \mathcal{A}` and $`p : \mathcal{A} \longrightarrow \mathcal{H}`
satisfying $`p \circ i = \operatorname{id}` and {name}`TauCeti.AInfinityHom.linearPart` of $`p`
sending $`e` to its class $`[e]`. -/
theorem CohomologicalUnit.exists_strictUnit_minimalModel {𝒜 : AInfinityAlgebra K A} {e : A}
    (he : 𝒜.CohomologicalUnit e) :
    ∃ (ℋ : AInfinityAlgebra K 𝒜.Cohomology) (i : AInfinityHom ℋ 𝒜) (p : AInfinityHom 𝒜 ℋ),
      ℋ.grading = 𝒜.cohomologyGrading ∧ ℋ.IsMinimal ∧
      (∀ x y : 𝒜.Cohomology, ℋ.m 2 ![x, y] = x * y) ∧ ℋ.StrictUnit (𝒜.cohomologyClass he.cycle) ∧
      i.IsQuasiIso ∧ p.IsQuasiIso ∧ p.comp i = AInfinityHom.id ℋ ∧
      p.linearPart e = 𝒜.cohomologyClass he.cycle := by
  have hp_e : 𝒜.minimalModelProjection.linearPart e = 𝒜.cohomologyClass he.cycle := by
    rw [linearPart_minimalModelProjection, cohomologyContraction_proj_of_mem_cycles _ he.cycle]
  obtain ⟨ℋ, g, hG, hmin, hm2, hstr, hg_iso, hg_lin⟩ :=
    𝒜.isMinimal_minimalModel.exists_strictUnit_isIso
      (hp_e ▸ 𝒜.isQuasiIso_minimalModelProjection.cohomologicalUnit he)
  have hg_bij := hg_iso.linearPart_bijective
  let g_inv : AInfinityHom 𝒜.minimalModel ℋ := g.inverse hg_bij
  have hg_inv_lin : g_inv.linearPart = LinearMap.id := LinearMap.ext fun c ↦ by
    simpa only [AInfinityHom.linearPart_comp, hg_lin, LinearMap.comp_id,
      AInfinityHom.linearPart_id, LinearMap.id_apply] using
      LinearMap.congr_fun (congrArg AInfinityHom.linearPart (g.inverse_comp_cancel hg_bij)) c
  refine ⟨ℋ, 𝒜.minimalModelInclusion.comp g, g_inv.comp 𝒜.minimalModelProjection,
    hG.trans 𝒜.minimalModel_grading, hmin, fun x y ↦ by rw [hm2, minimalModel_m_two], hstr,
    𝒜.isQuasiIso_minimalModelInclusion.comp hg_iso.isQuasiIso,
    (g.isIso_inverse hg_bij).isQuasiIso.comp 𝒜.isQuasiIso_minimalModelProjection, ?_, ?_⟩
  · rw [AInfinityHom.comp_assoc, ← AInfinityHom.comp_assoc 𝒜.minimalModelProjection,
      𝒜.minimalModelProjection_comp_minimalModelInclusion, AInfinityHom.id_comp,
      g.inverse_comp_cancel hg_bij]
  · rw [AInfinityHom.linearPart_comp, hg_inv_lin, LinearMap.id_comp, hp_e]

/-- Every cohomologically unital $`A_\infty` algebra over a field admits a strictly unital minimal
model on its cohomology, equipped with section-retraction $`A_\infty` quasi-isomorphisms. -/
theorem CohomologicallyUnital.exists_strictUnit_minimalModel {𝒜 : AInfinityAlgebra K A}
    (hu : 𝒜.CohomologicallyUnital) :
    ∃ (u : 𝒜.Cohomology) (ℋ : AInfinityAlgebra K 𝒜.Cohomology)
      (i : AInfinityHom ℋ 𝒜) (p : AInfinityHom 𝒜 ℋ),
      ℋ.grading = 𝒜.cohomologyGrading ∧ ℋ.IsMinimal ∧
      (∀ x y : 𝒜.Cohomology, ℋ.m 2 ![x, y] = x * y) ∧
      ℋ.StrictUnit u ∧ i.IsQuasiIso ∧ p.IsQuasiIso ∧ p.comp i = AInfinityHom.id ℋ :=
  let ⟨_, he⟩ := (cohomologicallyUnital_def 𝒜).1 hu
  let ⟨ℋ, i, p, hG, hmin, hm2, hstr, hi, hp, hpi, _⟩ := he.exists_strictUnit_minimalModel
  ⟨_, ℋ, i, p, hG, hmin, hm2, hstr, hi, hp, hpi⟩

/-- Over a field, an $`A_\infty` algebra is cohomologically unital iff it receives an $`A_\infty`
quasi-isomorphism from a strictly unital $`A_\infty` algebra (in the same carrier universe). -/
theorem cohomologicallyUnital_iff_exists_strictUnit_isQuasiIso (𝒜 : AInfinityAlgebra K A) :
    𝒜.CohomologicallyUnital ↔
      ∃ (B : Type uA) (_ : AddCommGroup B) (_ : Module K B) (ℬ : AInfinityAlgebra K B)
        (e : B) (f : AInfinityHom ℬ 𝒜), ℬ.StrictUnit e ∧ f.IsQuasiIso := by
  refine ⟨fun hu ↦ ?_, fun ⟨_, _, _, _, _, f, he, hf⟩ ↦
    hf.cohomologicallyUnital_iff.mp he.cohomologicallyUnital⟩
  obtain ⟨u, ℋ, i, _, _, _, _, hstr, hi, _, _⟩ := hu.exists_strictUnit_minimalModel
  exact ⟨𝒜.Cohomology, inferInstance, inferInstance, ℋ, u, i, hstr, hi⟩

/-- Over a field, an $`A_\infty` algebra is cohomologically unital iff it admits an $`A_\infty`
quasi-isomorphism to a strictly unital $`A_\infty` algebra (in the same carrier universe). -/
theorem cohomologicallyUnital_iff_exists_strictUnit_isQuasiIso_to (𝒜 : AInfinityAlgebra K A) :
    𝒜.CohomologicallyUnital ↔
      ∃ (B : Type uA) (_ : AddCommGroup B) (_ : Module K B) (ℬ : AInfinityAlgebra K B)
        (e : B) (g : AInfinityHom 𝒜 ℬ), ℬ.StrictUnit e ∧ g.IsQuasiIso := by
  refine ⟨fun hu ↦ ?_, fun ⟨_, _, _, _, _, g, he, hg⟩ ↦
    hg.cohomologicallyUnital_iff.mpr he.cohomologicallyUnital⟩
  obtain ⟨u, ℋ, _, p, _, _, _, hstr, _, hp, _⟩ := hu.exists_strictUnit_minimalModel
  exact ⟨𝒜.Cohomology, inferInstance, inferInstance, ℋ, u, p, hstr, hp⟩

end Field

end TauCeti.AInfinityAlgebra
