/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Hom
public import TauCeti.Examples.Algebra.Homology.SpectralSequence.AdicNotFaithful
public import TauCeti.Examples.CategoryTheory.Filtration.Decreasing
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the comparison theorem needs completeness

Let $`E` be the cohomological spectral sequence from page $`1` with
$`E_1^{p,-p} = \mathcal{l}^p \mathbb{Z} / \mathcal{l}^{p+1} \mathbb{Z}` for $`p \ge 0`
($`\mathbb{Z}/\mathcal{l}`), all other positions zero and all differentials zero
({name}`TauCeti.Examples.AdicNotFaithful.adicConverging`). It converges in degree $`0` to
$`\mathbb{Z}` with its $`\mathcal{l}`-adic filtration
({forward (full := TauCeti.Examples.AdicCompleteness.adicConvergence)}`adicConvergence`), and
strongly to $`\mathbb{Z}_{\mathcal{l}}` with its $`\mathcal{l}`-adic filtration
({forward (full := TauCeti.Examples.AdicCompleteness.padicConverging)}`padicConverging`,
{forward (full := TauCeti.Examples.AdicCompleteness.padicStrongConvergence)}`padicStrongConvergence`):
the inclusion $`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}` induces isomorphisms
$`\mathcal{l}^p \mathbb{Z} / \mathcal{l}^{p+1} \mathbb{Z} \cong \mathcal{l}^p \mathbb{Z}_{\mathcal{l}} / \mathcal{l}^{p+1} \mathbb{Z}_{\mathcal{l}}`
on all graded pieces
({forward (full := TauCeti.Examples.AdicCompleteness.bijective_grMapOfAntitone_algebraLinearMap)}`bijective_grMapOfAntitone_algebraLinearMap`).
The identity of $`E` and the inclusion $`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}` form a morphism of
weakly converging spectral sequences
({forward (full := TauCeti.Examples.AdicCompleteness.inclHom)}`inclHom`) whose spectral sequence
component is an isomorphism, but whose abutment component is not
({forward (full := TauCeti.Examples.AdicCompleteness.not_isIso_inclHom_h)}`not_isIso_inclHom_h`):
$`1 / (1 + \mathcal{l}) \in \mathbb{Z}_{\mathcal{l}}` is not an integer. The filtration of
$`\mathbb{Z}` is not complete
({name}`TauCeti.Examples.DecreasingFiltration.not_isComplete_adicFiltration`), so the comparison
theorem for strongly converging spectral sequences does not apply.
-/

@[expose] public section

open CategoryTheory Limits FilteredObject SpectralSequence TauCeti.Examples.AdicNotFaithful

namespace TauCeti.Examples.AdicCompleteness

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The {lean}`ℓ`-adic filtration $`F^p = \mathcal{l}^p \mathbb{Z}_{\mathcal{l}}` of the
$`\mathbb{Z}`-module $`\mathbb{Z}_{\mathcal{l}}`, with $`F^p = \mathbb{Z}_{\mathcal{l}}` for
$`p \le 0`. -/
noncomputable abbrev padic : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  adicFiltration (Ideal.span {(ℓ : ℤ)}) ℤ_[ℓ]

/-- The {lean}`ℓ`-adic filtration of the $`\mathbb{Z}`-module $`\mathbb{Z}_{\mathcal{l}}` is
complete. -/
theorem isComplete_padic : (padic ℓ).IsComplete :=
  isComplete_adicFiltration _ _

/-- The inclusion $`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}`, as a morphism of {lean}`ℓ`-adically
filtered $`\mathbb{Z}`-modules. -/
noncomputable def incl : adic (ℓ : ℤ) ⟶ padic ℓ :=
  ofAntitoneHom (hF := antitone_adicFiltration_step _ _) (hG := antitone_adicFiltration_step _ _)
    (Algebra.linearMap ℤ ℤ_[ℓ]) fun _ ↦ Submodule.smul_top_le_comap_smul_top _ _

/-- On elements, {lean}`incl ℓ` is the cast $`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}`. -/
lemma incl_hom_apply (n : ℤ) : (incl ℓ).hom.hom n = (n : ℤ_[ℓ]) := by
  simp [incl]

/-- The inclusion $`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}` induces a bijection
$`\mathcal{l}^p \mathbb{Z} / \mathcal{l}^{p+1} \mathbb{Z} \to \mathcal{l}^p \mathbb{Z}_{\mathcal{l}} / \mathcal{l}^{p+1} \mathbb{Z}_{\mathcal{l}}`
on every graded piece. -/
theorem bijective_grMapOfAntitone_algebraLinearMap (p : ℤ) :
    Function.Bijective (grMapOfAntitone (Algebra.linearMap ℤ ℤ_[ℓ])
      (fun p ↦ Submodule.smul_top_le_comap_smul_top (Ideal.span {(ℓ : ℤ)} ^ p.toNat) _) p) := by
  have hle : (p + 1).toNat ≤ p.toNat + 1 := by lia
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    induction y using Submodule.Quotient.induction_on with | _ x
    simp only [LinearMap.mem_ker, grMapOfAntitone_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, LinearMap.coe_restrict_apply,
      Algebra.linearMap_apply, eq_intCast, PadicInt.intCast_mem_span_natCast_pow_smul_top_iff] at hy
    simpa [Submodule.Quotient.mk_eq_zero] using
      (Ideal.mem_span_singleton_pow_smul_top_iff _ _ _).2 hy
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ y
    obtain ⟨y, hy⟩ := y
    obtain ⟨u, rfl⟩ := (Ideal.mem_span_natCast_pow_smul_top_iff _ _ _).1 hy
    -- `u ≡ a mod ℓ` for an integer `a`, so `ℓ^p u ≡ ℓ^p a mod ℓ^{p+1}`
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range u
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
    refine ⟨Submodule.Quotient.mk ⟨(ℓ : ℤ) ^ p.toNat * a,
      (Ideal.mem_span_singleton_pow_smul_top_iff _ _ _).2 (dvd_mul_right _ _)⟩, ?_⟩
    simp only [grMapOfAntitone_mk, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_sub, LinearMap.coe_restrict_apply,
      Algebra.linearMap_apply, eq_intCast, Ideal.mem_span_natCast_pow_smul_top_iff]
    refine (pow_dvd_pow _ hle).trans ?_
    obtain ⟨c, hc⟩ := ha
    exact ⟨-c, by push_cast; rw [pow_succ]; linear_combination -(ℓ : ℤ_[ℓ]) ^ p.toNat * hc⟩

/-- The inclusion $`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}` is an isomorphism on every graded
piece. -/
instance isIso_gr_map_incl (p : ℤ) : IsIso ((gr p).map (incl ℓ)) :=
  isIso_gr_map_ofAntitoneHom (hF := antitone_adicFiltration_step _ _)
    (hG := antitone_adicFiltration_step _ _) _ _ p (bijective_grMapOfAntitone_algebraLinearMap ℓ p)

/-- The spectral sequence of {lean}`adicConverging ℓ`, now converging weakly in degree $`0` to
$`\mathbb{Z}_{\mathcal{l}}` with its {lean}`ℓ`-adic filtration, through the comparison isomorphisms
of {lean}`adicConverging ℓ` followed by the isomorphisms
$`gr^p(\mathbb{Z}) \cong gr^p(\mathbb{Z}_{\mathcal{l}})` induced by the inclusion. -/
noncomputable def padicConverging :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) assignment {0} where
  E := (adicConverging (ℓ : ℤ)).E
  H _ := padic ℓ
  V :=
    { hasLimitPageAt pq h := (adicConverging (ℓ : ℤ)).V.hasLimitPageAt pq h
      comparison pq h :=
        (adicConverging (ℓ : ℤ)).V.comparison pq h ≪≫ asIso ((gr _).map (incl ℓ))
      isZero_gr m _ s h := (h ⟨(s, m - s), rfl, by simp⟩).elim }

/-- The identity of the spectral sequence and the inclusion
$`\mathbb{Z} \to \mathbb{Z}_{\mathcal{l}}` on the abutment form a morphism of weakly converging
spectral sequences. -/
noncomputable def inclHom : adicConverging (ℓ : ℤ) ⟶ padicConverging ℓ where
  f := 𝟙 _
  h _ := incl ℓ
  comm pq hpq := by
    dsimp only
    -- the limit-page instances of the source and target come from the two convergence
    -- structures, so `limitPageMap_id` matches only up to instances
    erw [limitPageMap_id, Category.id_comp]

/-- The spectral sequence component of {lean}`inclHom ℓ` is an isomorphism. -/
instance isIso_inclHom_f : IsIso (inclHom ℓ).f :=
  inferInstanceAs (IsIso (𝟙 _))

/-- *The abutment component of {lean}`inclHom ℓ` is not an isomorphism*: $`1 / (1 + \mathcal{l})` is
an element of $`\mathbb{Z}_{\mathcal{l}}` (as {lean}`ℓ` lies in the maximal ideal) which is not an
integer. -/
theorem not_isIso_inclHom_h : ¬ IsIso ((inclHom ℓ).h 0) := by
  intro h
  have : IsIso (incl ℓ).hom := ((FilteredObject.isIso_iff _).1 h).1
  have hsurj : Function.Surjective (incl ℓ).hom.hom := (asIso (incl ℓ).hom).toLinearEquiv.surjective
  exact PadicInt.intCast_not_surjective fun y ↦ (hsurj y).imp fun n hn ↦ by
    rwa [incl_hom_apply] at hn

/-- {lean}`adicConverging ℓ` converges in degree $`0` to $`\mathbb{Z}`: the {lean}`ℓ`-adic
filtration of $`\mathbb{Z}` is exhaustive and separated. This convergence to $`\mathbb{Z}` is not
strong, as the {lean}`ℓ`-adic filtration of $`\mathbb{Z}` is not complete
({name}`TauCeti.Examples.DecreasingFiltration.not_isComplete_adicFiltration`); the same spectral
sequence converges strongly to $`\mathbb{Z}_{\mathcal{l}}` ({forward}`padicStrongConvergence`). -/
noncomputable def adicConvergence :
    (adicConverging (ℓ : ℤ)).E.Convergence assignment {0} (adicConverging (ℓ : ℤ)).H where
  toWeakConvergence := (adicConverging (ℓ : ℤ)).V
  isExhaustive _ _ := isExhaustive_adicFiltration _ _
  isSeparated _ _ := DecreasingFiltration.isSeparated_adicFiltration (by
    simpa using (Fact.out : ℓ.Prime).ne_one)

/-- {lean}`padicConverging ℓ` converges strongly in degree $`0` to $`\mathbb{Z}_{\mathcal{l}}`. -/
noncomputable def padicStrongConvergence :
    (padicConverging ℓ).E.StrongConvergence assignment {0} (padicConverging ℓ).H where
  toWeakConvergence := (padicConverging ℓ).V
  isExhaustive _ _ := isExhaustive_adicFiltration _ _
  isSeparated _ _ := (isComplete_padic ℓ).isSeparated
  isComplete _ _ := isComplete_padic ℓ

/-- *Completeness is needed.* The morphism {lean}`inclHom ℓ`, from the converging spectral sequence
{lean}`adicConverging ℓ` (whose abutment $`\mathbb{Z}` is not complete) to the strongly converging
{lean}`padicConverging ℓ`, is an isomorphism on the spectral sequences but not on the abutments. -/
theorem isIso_inclHom_f_and_not_isIso_inclHom_h_and_not_isComplete_adic :
    IsIso (inclHom ℓ).f ∧ ¬ IsIso ((inclHom ℓ).h 0) ∧ ¬ (adic (ℓ : ℤ)).IsComplete :=
  ⟨inferInstance, not_isIso_inclHom_h ℓ,
    DecreasingFiltration.not_isComplete_adicFiltration
      (by exact_mod_cast (Fact.out : ℓ.Prime).two_le)⟩

end TauCeti.Examples.AdicCompleteness
