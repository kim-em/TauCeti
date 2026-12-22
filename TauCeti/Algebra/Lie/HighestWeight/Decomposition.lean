/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.Isotypic
public import TauCeti.Algebra.Lie.Multiplicity
public import TauCeti.Algebra.Lie.Weights.FormalCharacter
-- Non-public: these supply the inputs of the proofs, never the vocabulary of a statement.
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.Submodule.Decomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The packaged isotypic decomposition $`M \cong \bigoplus L(\lambda)^{m(\lambda)}`

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over an algebraically
closed field of characteristic zero, let $`H` be a Cartan subalgebra and $`b` a base of its root
system. Weyl's theorem decomposes a finite-dimensional $`L`-module $`M` into irreducible Lie
submodules, and {name}`LieModule.isotypicMultiplicity` counts how many of them lie in a given
isomorphism class, independently of the decomposition. This file assembles the two into the single
statement a consumer wants:

$`M \simeq_{K,L} \bigoplus_{(\lambda, k)} L(\lambda)`,

the sum being over pairs of a dominant integral weight $`\lambda` and a counter $`k` in
$`\operatorname{Fin}(m(\lambda))`, where $`m(\lambda)` is the multiplicity of $`L(\lambda)` in $`M`
({forward}`TauCeti.nonempty_lieModuleEquiv_directSum_irreducibleQuotient`). Only finitely many
multiplicities are nonzero, so all but finitely many summands are indexed by the empty type.
Consequently two finite-dimensional modules containing every $`L(\lambda)` equally often are
equivalent, their packaged decompositions being the same direct sum
({forward}`TauCeti.nonempty_lieModuleEquiv_iff_forall_isotypicMultiplicity_irreducibleQuotient_eq`).

The companion statement
{name (scope := "TauCeti.Algebra.Lie.UniversalEnveloping.Multiplicity")}`LieModule.nonempty_lieModuleEquiv_isotypicComponent`
of {module -checked}`TauCeti.Algebra.Lie.UniversalEnveloping.Multiplicity` decomposes one isotypic
component as a power $`S^{\oplus m}` of a single irreducible. It is not what proves the theorem
below: the proof does not decompose $`M` into its isotypic components, but regroups the
decomposition into irreducibles directly.

## The argument

Each irreducible summand $`N(i)` of a decomposition of $`M` carries a highest weight vector of a
dominant integral weight $`c(i)`, and two irreducible modules with highest weight vectors of the
same weight are equivalent, so $`N i \simeq L(c i)`
({name}`TauCeti.exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient`). Regrouping
the decomposition by the label $`c` is
{name}`DirectSum.nonempty_lieModuleEquiv_sigma_of_isInternal`, and what it asks for is that the
fibre of $`c` over $`\lambda` have exactly $`m(\lambda)` elements. That is
{forward}`TauCeti.natCard_eq_isotypicMultiplicity_irreducibleQuotient`, and it splits in two.

$`L(\lambda)` is irreducible, and finite-dimensional because $`\lambda` is dominant integral, so
{name}`LieModule.isotypicMultiplicity_eq_ncard_of_isInternal` counts the summands equivalent to it;
those are exactly the summands labelled $`\lambda`, by the classification of the irreducible highest
weight modules.

## The decomposition read on characters

Formal characters are additive over an internal decomposition
({name}`TauCeti.formalCharacter_eq_sum_of_isInternal`), so the same regrouping turns the
decomposition into the character identity
$`\operatorname{ch} M = \sum_\lambda m_\lambda \cdot \operatorname{ch} L(\lambda)`, the form in
which "decompose $`M` into irreducibles" becomes a computation. The formal character is defined only
for a finite-dimensional module, and $`L(\lambda)` is finite-dimensional at every dominant integral
$`\lambda` ({name}`TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral`); at a
non-dominant $`\lambda` it is infinite-dimensional
({name}`TauCeti.finiteDimensional_iff_isDominantIntegral_of_isHighestWeightVector`). So the sum does
not run over all of the dual $`H^*` ({name}`Module.Dual`):
{forward}`TauCeti.irreducibleFormalCharacter` names the
character of $`L(\lambda)` as a function of a weight _bundled with its dominance_, and the sum runs
over that subtype. {forward}`TauCeti.irreducibleFormalCharacter_def` unfolds it wherever the
finite-dimensionality instance is already at hand, so the definition itself never needs unfolding.

That character is never zero ({forward}`TauCeti.irreducibleFormalCharacter_ne_zero`), $`L(\lambda)`
being irreducible, so the character API is not vacuous.

Restricting the sum to the dominant integral weights loses nothing:
{forward}`TauCeti.isotypicMultiplicity_irreducibleQuotient_eq_zero_of_not_isDominantIntegral` says
that $`L(\lambda)` for a non-dominant $`\lambda` has multiplicity zero in every finite-dimensional
module, so every multiplicity the sum omits is zero.

## Main definitions

* {forward}`TauCeti.irreducibleFormalCharacter`: the formal character of $`L(\lambda)`, at a
  dominant integral $`\lambda`.

## Main results

* {forward}`TauCeti.natCard_eq_isotypicMultiplicity_irreducibleQuotient`: *the summands of a
  decomposition labelled by a dominant integral $`\lambda` are counted by the multiplicity of
  $`L(\lambda)`.*
* {forward}`TauCeti.nonempty_lieModuleEquiv_directSum_irreducibleQuotient`: *the packaged isotypic
  decomposition* $`M \simeq \bigoplus_\lambda L(\lambda)^{m(\lambda)}`.
* {forward}`TauCeti.nonempty_lieModuleEquiv_iff_forall_isotypicMultiplicity_irreducibleQuotient_eq`:
  two finite-dimensional modules are equivalent exactly when every $`L(\lambda)` occurs in them
  equally often.
* {forward}`TauCeti.iSup_isotypicComponent_irreducibleQuotient_eq_top`: a finite-dimensional module
  is the sum of its $`L(\lambda)`-isotypic components over the dominant integral weights $`\lambda`.
* {forward}`TauCeti.isotypicMultiplicity_irreducibleQuotient_eq_zero_of_not_isDominantIntegral`:
  $`L(\lambda)` of a non-dominant weight $`\lambda` has multiplicity zero in every
  finite-dimensional module.
* {forward}`TauCeti.genWeightSpace_ne_bot_of_isotypicMultiplicity_irreducibleQuotient_ne_zero`:
  an irreducible with nonzero multiplicity has its highest weight among the weights of $`M`.
* {forward}`TauCeti.irreducibleFormalCharacter_ne_zero`: *the character of $`L(\mathrm{lam})` is
  nonzero.*
* {forward}`TauCeti.formalCharacter_eq_finsum_isotypicMultiplicity_smul`: *the character of a
  finite-dimensional module is the multiplicity-weighted sum of the irreducible characters.*

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §6.3 (complete
  reducibility) and §§20.3, 21.2 (the classification of the finite-dimensional irreducible
  modules).
-/

public section

namespace TauCeti

-- `TauCeti.LieModule` and `TauCeti.DirectSum` exist in the imports, so the root namespaces are
-- named explicitly.
open LieAlgebra _root_.LieModule Module

open scoped _root_.DirectSum

universe u v w w₁

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

variable (b : (IsKilling.rootSystem H).Base)

/-! ### The multiplicity counts the summands with a given label -/

section Count

variable {ι : Type w₁} [Finite ι] [DecidableEq ι]
  (N : ι → LieSubmodule K L M) (h : DirectSum.IsInternal fun i ↦ (N i).toSubmodule)
  (hirr : ∀ i, LieModule.IsIrreducible K L (N i)) (c : ι → Dual K H)
  (hc : ∀ i, Nonempty ((N i : Type w) ≃ₗ⁅K,L⁆ irreducibleQuotient b (c i)))

include h hirr hc

/-- *The multiplicity of $`L(\mathrm{lam})` counts the summands labelled {lean}`lam`.* For a finite
decomposition of {lean}`M` into irreducible Lie submodules, each labelled by a weight whose
{lean}`L` it is a copy of, and for a dominant integral weight {lean}`lam`, the number of indices
carrying the label {lean}`lam` is the multiplicity of $`L(\mathrm{lam})` in {lean}`M`. -/
theorem natCard_eq_isotypicMultiplicity_irreducibleQuotient {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) :
    Nat.card {i // c i = lam}
      = LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) := by
  -- `L(lam)` is an irreducible, finite-dimensional module, so the counting theorem applies.
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have hset : {i | Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ (N i : Type w))}
      = {i | c i = lam} := by
    ext i
    constructor
    · rintro ⟨e⟩
      exact ((nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
        (isHighestWeightVector_irreducibleQuotientGenerator b lam)
        (isHighestWeightVector_irreducibleQuotientGenerator b (c i))).mp
          ⟨e.trans (hc i).some⟩).symm
    · exact fun hi ↦ ⟨(hi ▸ (hc i).some).symm⟩
  rw [LieModule.isotypicMultiplicity_eq_ncard_of_isInternal N h hirr, hset]
  -- `Set.ncard` is `Nat.card` of the coercion, and `↥{i | c i = lam}` is equivalent to
  -- `{i // c i = lam}`.
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

end Count

/-! ### The packaged decomposition -/

/-- *The packaged isotypic decomposition.* A finite-dimensional module over a Killing-semisimple Lie
algebra in characteristic zero over an algebraically closed field is the direct sum of the modules
$`L(\mathrm{lam})`, indexed by a dominant integral weight $`\mathrm{lam}` together with a counter
running over the multiplicity of $`L(\mathrm{lam})` in the module.

Only finitely many multiplicities are nonzero, so all but finitely many of the summands are
indexed by {lean}`Fin 0`. -/
theorem nonempty_lieModuleEquiv_directSum_irreducibleQuotient [FiniteDimensional K M] :
    Nonempty (M ≃ₗ⁅K,L⁆
      ⨁ q : (Σ lam : {l : Dual K H // IsDominantIntegral b l},
          Fin (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val))),
        irreducibleQuotient b q.1.val) := by
  classical
  have _ := complementedLattice_lieSubmodule_of_isKilling K L M
  obtain ⟨k, N, hint, hirr⟩ := exists_isInternal_isIrreducible K L M
  choose c hcdom hcequiv using fun i ↦
    have _ := hirr i
    exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient
      (M := (N i : Type w)) b
  refine DirectSum.nonempty_lieModuleEquiv_sigma_of_isInternal
    (S := fun s : {l : Dual K H // IsDominantIntegral b l} ↦ irreducibleQuotient b s.val)
    (m := fun s ↦ LieModule.isotypicMultiplicity K L M (irreducibleQuotient b s.val))
    N hint (fun i ↦ ⟨c i, hcdom i⟩) hcequiv fun s ↦ ?_
  have hiff : ∀ i, ((⟨c i, hcdom i⟩ : {l : Dual K H // IsDominantIntegral b l}) = s)
      ↔ c i = (s : Dual K H) := fun _ ↦ Subtype.ext_iff
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact natCard_eq_isotypicMultiplicity_irreducibleQuotient b N hint hirr c hcequiv s.property

section Equivalence

variable {N : Type w₁} [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]

/-- *A finite-dimensional module is determined by its multiplicities.* Two finite-dimensional
{lean}`L`-modules are equivalent exactly when every $`L(\lambda)`, for $`\lambda` dominant integral,
occurs in them equally often. -/
theorem nonempty_lieModuleEquiv_iff_forall_isotypicMultiplicity_irreducibleQuotient_eq
    [FiniteDimensional K M] [FiniteDimensional K N] :
    Nonempty (M ≃ₗ⁅K,L⁆ N) ↔ ∀ lam : Dual K H, IsDominantIntegral b lam →
      isotypicMultiplicity K L M (irreducibleQuotient b lam) =
        isotypicMultiplicity K L N (irreducibleQuotient b lam) := by
  refine ⟨fun ⟨e⟩ _ _ ↦ isotypicMultiplicity_eq_of_lieModuleEquiv e, fun h ↦ ?_⟩
  obtain ⟨eM⟩ := nonempty_lieModuleEquiv_directSum_irreducibleQuotient (M := M) b
  obtain ⟨eN⟩ := nonempty_lieModuleEquiv_directSum_irreducibleQuotient (M := N) b
  -- The two packaged decompositions are indexed by the same multiplicities, so are one direct sum.
  have key : ∀ m m' : {l : Dual K H // IsDominantIntegral b l} → ℕ, m = m' →
      Nonempty ((⨁ q : Σ lam, Fin (m lam), irreducibleQuotient b q.1.val) ≃ₗ⁅K,L⁆
        ⨁ q : Σ lam, Fin (m' lam), irreducibleQuotient b q.1.val) := by
    rintro m _ rfl
    exact ⟨LieModuleEquiv.refl⟩
  obtain ⟨f⟩ := key _ _ (funext fun lam ↦ h lam.val lam.property)
  exact ⟨eM.trans (f.trans eN.symm)⟩

end Equivalence

variable (M) in
/-- *A finite-dimensional module is the sum of its $`L(\mathrm{lam})`-isotypic components*,
$`\mathrm{lam}` running over the dominant integral weights. -/
theorem iSup_isotypicComponent_irreducibleQuotient_eq_top [FiniteDimensional K M] :
    ⨆ lam : {l : Dual K H // IsDominantIntegral b l},
      isotypicComponent K L M (irreducibleQuotient b lam.val) = ⊤ := by
  obtain ⟨k, N, hint, hirr⟩ := exists_isInternal_isIrreducible_of_isKilling K L M
  refine top_unique <| LieSubmodule.iSup_toSubmodule_eq_top.mp hint.submodule_iSup_eq_top ▸
    iSup_le fun i ↦ ?_
  have := hirr i
  obtain ⟨lam, hlam, e⟩ :=
    exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient (M := N i) b
  exact le_iSup_of_le ⟨lam, hlam⟩ ((N i).le_isotypicComponent_of_equiv e)

/-! ### The character of the irreducible module of a dominant integral weight -/

/-- *The formal character of the highest weight module $`L(\mathrm{lam})`* of a dominant integral
weight {lean}`lam`, which
{name}`TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral` makes
finite-dimensional. The weight is bundled with its dominance so that the character is a function of
a single argument, and can therefore index a sum. It is nonzero
({forward}`TauCeti.irreducibleFormalCharacter_ne_zero`). -/
noncomputable def irreducibleFormalCharacter
    (lam : {l : Dual K H // IsDominantIntegral b l}) : AddMonoidAlgebra ℤ (Dual K H) :=
  haveI := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
  formalCharacter K H (irreducibleQuotient b lam.val)

-- This private reduction is required by Lean's module system: an exported theorem cannot unfold
-- the opaque exported definition directly while checking its public signature.
private theorem irreducibleFormalCharacter_def_aux
    (lam : {l : Dual K H // IsDominantIntegral b l})
    [FiniteDimensional K (irreducibleQuotient b lam.val)] :
    irreducibleFormalCharacter b lam = formalCharacter K H (irreducibleQuotient b lam.val) := rfl

/-- *The character of $`L(\mathrm{lam})` is the formal character of $`L(\mathrm{lam})`.* With the
finite-dimensionality instance in hand, {name}`TauCeti.irreducibleFormalCharacter` needs no
unfolding. -/
@[simp]
theorem irreducibleFormalCharacter_def
    (lam : {l : Dual K H // IsDominantIntegral b l})
    [FiniteDimensional K (irreducibleQuotient b lam.val)] :
    irreducibleFormalCharacter b lam = formalCharacter K H (irreducibleQuotient b lam.val) :=
  irreducibleFormalCharacter_def_aux b lam

/-- *The character of $`L(\mathrm{lam})` is nonzero.* The character records the dimension of
$`L(\mathrm{lam})`, which is nonzero, $`L(\mathrm{lam})` being irreducible. -/
@[simp]
theorem irreducibleFormalCharacter_ne_zero (lam : {l : Dual K H // IsDominantIntegral b l}) :
    irreducibleFormalCharacter b lam ≠ 0 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
  have _ := LieModule.nontrivial_of_isIrreducible (R := K) (L := L)
    (M := irreducibleQuotient b lam.val)
  rw [irreducibleFormalCharacter_def, Ne, formalCharacter_eq_zero_iff, Module.finrank_zero_iff]
  exact not_subsingleton _

/-! ### The multiplicity-weighted sum of irreducible characters -/

variable {b}

/-- *$`L(\mathrm{lam})` of a non-dominant weight has multiplicity zero in every finite-dimensional
module.* A nonzero multiplicity gives a nonzero morphism out of $`L(\mathrm{lam})`, which is
irreducible ({name}`TauCeti.isIrreducible_irreducibleQuotient`); that morphism is then injective, so
it would make $`L(\mathrm{lam})` finite-dimensional, hence {lean}`lam` dominant integral. -/
theorem isotypicMultiplicity_irreducibleQuotient_eq_zero_of_not_isDominantIntegral
    [FiniteDimensional K M] {lam : Dual K H} (hlam : ¬ IsDominantIntegral b lam) :
    LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) = 0 := by
  by_contra hne
  -- a nonzero multiplicity produces a nonzero morphism out of `L(lam)`
  have hsub : ¬ Subsingleton (irreducibleQuotient b lam →ₗ⁅K,L⁆ M) := by
    intro hsub
    refine hne ?_
    rw [LieModule.isotypicMultiplicity_def]
    have := hsub
    exact finrank_zero_of_subsingleton
  obtain ⟨f, hf⟩ : ∃ f : irreducibleQuotient b lam →ₗ⁅K,L⁆ M, f ≠ 0 := by
    rw [not_subsingleton_iff_nontrivial] at hsub
    exact exists_ne 0
  -- `L(lam)` being irreducible, the morphism is injective, so `L(lam)` is finite-dimensional and
  -- `lam` is dominant
  have hker : f.ker = ⊥ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top f.ker).resolve_right fun htop ↦ hf ?_
    refine LieModuleHom.ext fun x ↦ ?_
    simpa using (htop ▸ LieSubmodule.mem_top x : x ∈ f.ker)
  have : FiniteDimensional K (irreducibleQuotient b lam) :=
    Module.Finite.of_injective (f : irreducibleQuotient b lam →ₗ[K] M)
      ((LieModuleHom.ker_eq_bot f).mp hker)
  exact hlam ((finiteDimensional_iff_isDominantIntegral_of_isHighestWeightVector
    (isHighestWeightVector_irreducibleQuotientGenerator b lam)).mp inferInstance)

variable (b) in
/-- *The character of a finite-dimensional module is the multiplicity-weighted sum of the
irreducible characters.* A decomposition into irreducibles labels each summand by the dominant
integral weight whose $`L(\mathrm{lam})` it is a copy of; characters are additive over the
decomposition, and the summands carrying a given label are counted by the multiplicity of
$`L(\mathrm{lam})` ({name}`TauCeti.natCard_eq_isotypicMultiplicity_irreducibleQuotient`). -/
theorem formalCharacter_eq_finsum_isotypicMultiplicity_smul [FiniteDimensional K M] :
    formalCharacter K H M
      = ∑ᶠ lam : {l : Dual K H // IsDominantIntegral b l},
          (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) •
            irreducibleFormalCharacter b lam := by
  classical
  have := complementedLattice_lieSubmodule_of_isKilling K L M
  obtain ⟨k, N, hint, hirr⟩ := exists_isInternal_isIrreducible K L M
  choose c hcdom hcequiv using fun i ↦
    have := hirr i
    exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient
      (M := (N i : Type w)) b
  -- the labelling of the summands by dominant integral weights
  set d : Fin k → {l : Dual K H // IsDominantIntegral b l} := fun i ↦ ⟨c i, hcdom i⟩ with hd
  have hcard : ∀ lam : {l : Dual K H // IsDominantIntegral b l},
      (Finset.univ.filter fun i ↦ d i = lam).card
        = LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) := by
    intro lam
    rw [← natCard_eq_isotypicMultiplicity_irreducibleQuotient b N hint hirr c hcequiv lam.property,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp [hd, Subtype.ext_iff]
  have hchar : ∀ i, formalCharacter K H (N i : Type w) = irreducibleFormalCharacter b (d i) := by
    intro i
    have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral (hcdom i)
    rw [irreducibleFormalCharacter_def]
    exact formalCharacter_congr ((hcequiv i).some.restrictLie H)
  -- the summands with a label outside the image of the labelling are absent, so the sum is finite
  have hsupp : (Function.support fun lam : {l : Dual K H // IsDominantIntegral b l} ↦
      (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) •
        irreducibleFormalCharacter b lam) ⊆ (Finset.univ.image d : Finset _) := by
    intro lam hlam
    by_contra hmem
    refine hlam ?_
    have : (Finset.univ.filter fun i ↦ d i = lam).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i hi ↦ hmem ?_)
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
    simp only [← hcard lam, this, Nat.cast_zero, zero_smul]
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp, formalCharacter_eq_sum_of_isInternal hint]
  simp only [hchar]
  rw [Finset.sum_comp (fun lam ↦ irreducibleFormalCharacter b lam) d]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℤ, hcard lam]

variable (b) in
/-- *Any irreducible $`L(\mathrm{lam})` occurring with nonzero multiplicity in {lean}`M` has
{lean}`lam` as a weight of {lean}`M`.* A nonzero morphism
{lean}`irreducibleQuotient b lam →ₗ⁅K,L⁆ M` cannot kill the canonical generator (which spans
$`L(\mathrm{lam})` over {lean}`L`), so it sends that generator to a highest weight vector of weight
{lean}`lam` in {lean}`M` ({name}`TauCeti.IsHighestWeightVector.map`). -/
theorem genWeightSpace_ne_bot_of_isotypicMultiplicity_irreducibleQuotient_ne_zero
    {lam : Dual K H}
    (h : LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) ≠ 0) :
    genWeightSpace M (lam : H → K) ≠ ⊥ := by
  have hsub : ¬ Subsingleton (irreducibleQuotient b lam →ₗ⁅K,L⁆ M) := fun hsub ↦
    h (by rw [LieModule.isotypicMultiplicity_def]; exact finrank_zero_of_subsingleton)
  obtain ⟨f, hf⟩ : ∃ f : irreducibleQuotient b lam →ₗ⁅K,L⁆ M, f ≠ 0 := by
    rw [not_subsingleton_iff_nontrivial] at hsub
    exact exists_ne 0
  have hfv : f (irreducibleQuotientGenerator b lam) ≠ 0 := fun h0 ↦ by
    have htop : f.ker = ⊤ := top_unique <| by
      rw [← lieSpan_irreducibleQuotientGenerator_eq_top b lam, LieSubmodule.lieSpan_le]
      exact Set.singleton_subset_iff.mpr h0
    exact hf (LieModuleHom.ext fun x ↦ (htop ▸ LieSubmodule.mem_top x : x ∈ f.ker))
  exact ((isHighestWeightVector_irreducibleQuotientGenerator b lam).map f hfv).genWeightSpace_ne_bot

end TauCeti
