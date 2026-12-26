/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.ResidueField
public import TauCeti.RingTheory.AdicCompletion.Torsion
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.MatlisDuality.FiniteLength
import scripts.DocRoles

set_option doc.verso true

/-!
# The endomorphisms of the injective hull of the residue field

Let $`R` be a Noetherian local ring with maximal ideal $`\mathfrak{m}` and residue field $`\kappa`,
and let $`\iota : \kappa \to E` be an injective envelope of $`\kappa`. Every element of $`E` is
killed by a power of $`\mathfrak{m}`, so the $`\mathfrak{m}`-adic completion $`\hat{R}` acts on $`E`
({name}`TauCeti.AdicCompletion.torsionModule`). This file proves that this action identifies
$`\hat{R}` with the ring of $`R`-linear endomorphisms of $`E`: in Matlis duality notation,
$`D(E) = \operatorname{Hom}_R(E, E) \cong \hat{R}`. Neither completeness of $`R` nor finiteness of
$`\kappa` is assumed.

The identification is assembled from the layers $`E[\mathfrak{m}^n]` of elements killed by
$`\mathfrak{m}^n`. Each layer is the Matlis dual $`\operatorname{Hom}_R(R / \mathfrak{m}^n, E)` of a
module of finite length, so finite-length biduality makes every linear map
$`E[\mathfrak{m}^n] \to E` a multiplication by a scalar, and that scalar is determined modulo
$`\mathfrak{m}^n`, because the annihilator of $`E[J]` is $`J` for every ideal $`J`. An endomorphism
of $`E` is therefore a compatible system of residues modulo $`\mathfrak{m}^n`, that is, an element
of $`\hat{R}`.

## Main declarations

* {forward}`TauCeti.IsInjectiveEnvelope.mem_primaryComponent`: every element of $`E` is killed by a
  power of $`\mathfrak{m}`, the hypothesis of {name}`TauCeti.AdicCompletion.torsionModule`.
* {forward}`TauCeti.IsInjectiveEnvelope.adicCompletionEquivEnd`: the $`R`-algebra isomorphism
  $`\hat{R} \simeq \operatorname{End}_R(E)` given by the completion action, with
  {forward (full := TauCeti.IsInjectiveEnvelope.adicCompletionEquivEnd_apply_of_mem)}`adicCompletionEquivEnd_apply_of_mem`
  and
  {forward (full := TauCeti.IsInjectiveEnvelope.evalₐ_adicCompletionEquivEnd_symm)}`evalₐ_adicCompletionEquivEnd_symm`
  computing it and its inverse through residues modulo $`\mathfrak{m}^n`.
* {forward}`TauCeti.IsInjectiveEnvelope.finite_adicCompletion_end`: $`\operatorname{End}_R(E)` is a
  cyclic, hence finite, module over the completion.
* {forward}`TauCeti.IsInjectiveEnvelope.finite_end`: when $`R` is complete,
  $`\operatorname{End}_R(E)` is a finite $`R`-module.

## References

* The Stacks Project, Section 47.7, Matlis duality, Tag 08Z1, and Lemma 47.7.5, Tag 08Z6.
* W. Bruns, J. Herzog, _Cohen–Macaulay rings_, Section 3.2.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing Submodule

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] {E : Type v} [AddCommGroup E] [Module R E]
  {ι : ResidueField R →ₗ[R] E}

variable [IsNoetherianRing R]

namespace IsInjectiveEnvelope

/-- Every element of an injective envelope of the residue field is killed by a power of
$`\mathfrak{m}`. -/
theorem mem_primaryComponent (hι : IsInjectiveEnvelope ι) (x : E) :
    x ∈ (maximalIdeal R).primaryComponent E :=
  hι.isEssential_range.primaryComponent_maximalIdeal_eq_top ▸ mem_top

/-- The completion action on an injective envelope of the residue field, as an algebra map into
the endomorphisms. -/
private def toEnd (hι : IsInjectiveEnvelope ι) :
    AdicCompletion (maximalIdeal R) R →ₐ[R] Module.End R E :=
  letI := AdicCompletion.torsionModule hι.mem_primaryComponent
  haveI := AdicCompletion.torsionModule_isScalarTower hι.mem_primaryComponent
  Algebra.lsmul R R E

private theorem toEnd_apply (hι : IsInjectiveEnvelope ι) (a : AdicCompletion (maximalIdeal R) R)
    {x : E} {n : ℕ} (hx : x ∈ torsionBySet R E ↑(maximalIdeal R ^ n)) {r : R}
    (ha : AdicCompletion.evalₐ (maximalIdeal R) n a = Ideal.Quotient.mk _ r) :
    toEnd hι a x = r • x :=
  a.torsion_smul_eq _ x r hx ha

private theorem toEnd_injective [Small.{v} R] (hι : IsInjectiveEnvelope ι) :
    Function.Injective (toEnd hι) := by
  have := hι.moduleInjective
  refine (injective_iff_map_eq_zero _).mpr fun a ha => AdicCompletion.ext_evalₐ fun n => ?_
  -- A residue of `a` modulo `𝔪ⁿ` kills `E[𝔪ⁿ]`, so it lies in `𝔪ⁿ`.
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n a)
  rw [map_zero, ← hr, Ideal.Quotient.eq_zero_iff_mem,
    ← annihilator_torsionBySet_of_injective hι.injective (maximalIdeal R ^ n)]
  exact mem_annihilator.mpr fun x hx => by
    rw [← toEnd_apply hι a hx hr.symm, ha, LinearMap.zero_apply]

private theorem toEnd_surjective [Small.{v} R] (hι : IsInjectiveEnvelope ι) :
    Function.Surjective (toEnd hι) := by
  have := hι.moduleInjective
  intro φ
  -- On `E[𝔪ⁿ]` the endomorphism `φ` is multiplication by some `r n`.
  choose r hr using fun n => hι.exists_eq_smul_subtype
    (isFiniteLength_quotient_maximalIdeal_pow n)
    (φ ∘ₗ (torsionBySet R E ↑(maximalIdeal R ^ n)).subtype)
  have hφ (n : ℕ) {x : E} (hx : x ∈ torsionBySet R E ↑(maximalIdeal R ^ n)) : φ x = r n • x := by
    simpa using LinearMap.congr_fun (hr n) ⟨x, hx⟩
  -- The scalars `r n` form an adic Cauchy sequence, since `r m - r n` kills `E[𝔪ᵐ]` for `m ≤ n`.
  have hcauchy : AdicCompletion.IsAdicCauchy (maximalIdeal R) R r := fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      ← annihilator_torsionBySet_of_injective hι.injective (maximalIdeal R ^ m)]
    refine mem_annihilator.mpr fun x hx => ?_
    rw [sub_smul, ← hφ m hx,
      ← hφ n (torsionBySet_le_torsionBySet_pow _ _ hmn (maximalIdeal R) hx), sub_self]
  refine ⟨AdicCompletion.mkₐ (maximalIdeal R) ⟨r, @hcauchy⟩, LinearMap.ext fun x => ?_⟩
  obtain ⟨n, hn⟩ := ((maximalIdeal R).primaryComponent_mem E x).mp (hι.mem_primaryComponent x)
  rw [toEnd_apply hι _ hn (AdicCompletion.evalₐ_mkₐ _ n ⟨r, @hcauchy⟩), hφ n hn]

variable [Small.{v} R]

/-- *The endomorphisms of the injective hull of the residue field are the completion.* For an
injective envelope {lean}`E` of the residue field of a Noetherian local ring {lean}`R`, the action
of the $`\mathfrak{m}`-adic completion on {lean}`E` is an isomorphism of {lean}`R`-algebras
$`\hat{R} \simeq \operatorname{End}_R(E)`. In Matlis duality notation,
$`D(E) = \operatorname{Hom}_R(E, E) \cong \hat{R}`. -/
def adicCompletionEquivEnd (hι : IsInjectiveEnvelope ι) :
    AdicCompletion (maximalIdeal R) R ≃ₐ[R] Module.End R E :=
  AlgEquiv.ofBijective (toEnd hι) ⟨toEnd_injective hι, toEnd_surjective hι⟩

/-- A completed scalar acts on an element killed by $`\mathfrak{m}^n` through any representative of
its residue modulo $`\mathfrak{m}^n`. -/
theorem adicCompletionEquivEnd_apply_of_mem (hι : IsInjectiveEnvelope ι)
    (a : AdicCompletion (maximalIdeal R) R) {x : E} {n : ℕ}
    (hx : x ∈ torsionBySet R E ↑(maximalIdeal R ^ n)) {r : R}
    (ha : AdicCompletion.evalₐ (maximalIdeal R) n a = Ideal.Quotient.mk _ r) :
    hι.adicCompletionEquivEnd a x = r • x :=
  toEnd_apply hι a hx ha

/-- The isomorphism is the canonical completion action on the $`\mathfrak{m}`-power-torsion module
{lean}`E`. -/
theorem adicCompletionEquivEnd_apply (hι : IsInjectiveEnvelope ι)
    (hM : ∀ x : E, x ∈ (maximalIdeal R).primaryComponent E)
    (a : AdicCompletion (maximalIdeal R) R) (x : E) :
    letI := AdicCompletion.torsionModule hM
    hι.adicCompletionEquivEnd a x = a • x := by
  obtain ⟨n, hn⟩ := ((maximalIdeal R).primaryComponent_mem E x).mp (hM x)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n a)
  rw [hι.adicCompletionEquivEnd_apply_of_mem a hn hr.symm, a.torsion_smul_eq hM x r hn hr.symm]

/-- The endomorphisms of {lean}`E` form a cyclic module over the completion, generated by the
identity. In Matlis duality notation, $`D(E) = \operatorname{Hom}_R(E, E)` is a finite
$`\hat{R}`-module. -/
theorem finite_adicCompletion_end (hι : IsInjectiveEnvelope ι) :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    Module.Finite (AdicCompletion (maximalIdeal R) R) (Module.End R E) := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  refine Module.Finite.of_surjective
    (LinearMap.toSpanSingleton (AdicCompletion (maximalIdeal R) R) _ LinearMap.id)
    fun φ ↦ ⟨hι.adicCompletionEquivEnd.symm φ, LinearMap.ext fun x ↦ ?_⟩
  simpa using (hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent
    (hι.adicCompletionEquivEnd.symm φ) x).symm

/-- The image of an element of {lean}`R` acts by its scalar multiplication. -/
@[simp]
theorem adicCompletionEquivEnd_of (hι : IsInjectiveEnvelope ι) (r : R) (x : E) :
    hι.adicCompletionEquivEnd (AdicCompletion.of (maximalIdeal R) R r) x = r • x := by
  obtain ⟨n, hn⟩ := ((maximalIdeal R).primaryComponent_mem E x).mp (hι.mem_primaryComponent x)
  exact hι.adicCompletionEquivEnd_apply_of_mem _ hn (AdicCompletion.evalₐ_of _ n r)

/-- Over a complete Noetherian local ring, every endomorphism of the injective hull of the
residue field is scalar multiplication. -/
theorem exists_eq_smul_id [IsAdicComplete (maximalIdeal R) R]
    (hι : IsInjectiveEnvelope ι) (f : Module.End R E) : ∃ r : R, f = r • LinearMap.id := by
  obtain ⟨r, hr⟩ := (AdicCompletion.of_bijective (maximalIdeal R) R).surjective
    (hι.adicCompletionEquivEnd.symm f)
  refine ⟨r, LinearMap.ext fun x ↦ ?_⟩
  have h := hι.adicCompletionEquivEnd_of r x
  rw [hr, AlgEquiv.apply_symm_apply] at h
  exact h

/-- Over a complete Noetherian local ring, the endomorphisms of the injective hull of the residue
field form a cyclic, hence finite, {lean}`R`-module, generated by the identity. In Matlis duality
notation, $`D(E) = \operatorname{Hom}_R(E, E) \cong R` is finite. -/
theorem finite_end [IsAdicComplete (maximalIdeal R) R] (hι : IsInjectiveEnvelope ι) :
    Module.Finite R (Module.End R E) :=
  Module.Finite.of_surjective (LinearMap.toSpanSingleton R _ LinearMap.id) fun φ ↦ by
    obtain ⟨r, rfl⟩ := hι.exists_eq_smul_id φ
    exact ⟨r, by simp⟩

/-- The completed scalar of an endomorphism {lean}`φ` has residue $`[r]` modulo $`\mathfrak{m}^n`
whenever {lean}`φ` is multiplication by {lean}`r` on the elements killed by $`\mathfrak{m}^n`. -/
theorem evalₐ_adicCompletionEquivEnd_symm (hι : IsInjectiveEnvelope ι) (φ : Module.End R E)
    {n : ℕ} {r : R} (hφ : ∀ x ∈ torsionBySet R E ↑(maximalIdeal R ^ n), φ x = r • x) :
    AdicCompletion.evalₐ (maximalIdeal R) n (hι.adicCompletionEquivEnd.symm φ) =
      Ideal.Quotient.mk _ r := by
  have := hι.moduleInjective
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (maximalIdeal R) n (hι.adicCompletionEquivEnd.symm φ))
  rw [← hs, Ideal.Quotient.eq,
    ← annihilator_torsionBySet_of_injective hι.injective (maximalIdeal R ^ n)]
  refine mem_annihilator.mpr fun x hx => ?_
  rw [sub_smul, ← hι.adicCompletionEquivEnd_apply_of_mem _ hx hs.symm,
    AlgEquiv.apply_symm_apply, hφ x hx, sub_self]

end IsInjectiveEnvelope

end TauCeti
