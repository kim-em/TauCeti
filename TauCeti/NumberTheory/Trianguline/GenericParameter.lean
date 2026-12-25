/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.NormUnitPartCharacter
public import TauCeti.RingTheory.AlgebraicCharacter
import TauCeti.NumberTheory.Padics.AlgebraicCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Generic and regular parameters of trianguline representations

Let $`K` be a finite extension of $`\mathbb{Q}_p` and $`E` a coefficient field containing the images
of the embeddings $`\sigma : K \to E`. A trianguline representation has a _parameter_: an ordered
tuple $`\delta = (\delta_i)` of characters $`\delta_i : K^x \to E^x`, the characters of the rank-one
graded pieces of a triangulation of its $`(\varphi, \Gamma)`-module. The cohomology of a rank-one
$`(\varphi, \Gamma)`-module $`R(\delta)` is exceptional exactly when
$`\delta = \prod_{\sigma} x_{\sigma}^{-a_{\sigma}}` (nonzero $`H^0`) or
$`\delta = \varepsilon \prod_{\sigma} x_{\sigma}^{a_{\sigma}}` (nonzero $`H^2`) with all
$`a_{\sigma} \ge 0`, where $`x_{\sigma}` is the character of the embedding $`\sigma` and
$`\varepsilon = N_{K/\mathbb{Q}_p} |N_{K/\mathbb{Q}_p}|` ({name}`TauCeti.normUnitPartCharacter`).
Breuil, Hellmann and Schraen impose two conditions on parameters by excluding such ratios.

* $`\delta` is *regular* ({forward}`TauCeti.IsRegularTriangulineParameter`, the locus
  $`T_{\mathrm{reg}}^n`) if for all $`i \ne j` the ratio $`\delta_i / \delta_j` is neither
  $`\prod_{\sigma} x_{\sigma}^{-a_{\sigma}}` nor
  $`\varepsilon \prod_{\sigma} x_{\sigma}^{a_{\sigma}}` with all $`a_{\sigma} \ge 0`: then the
  extension groups $`\operatorname{Ext}^1(R(\delta_j), R(\delta_i))` all have the generic dimension.
* $`\delta` is *generic* ({forward}`TauCeti.IsGenericTriangulineParameter`, the locus $`T_0^n`) if
  for all $`i \ne j` neither $`\delta_i / \delta_j` nor $`\varepsilon \delta_j / \delta_i` is an
  algebraic character, that is, $`\delta_i / \delta_j` is neither an algebraic character nor
  $`\varepsilon` times one, whatever the signs of the exponents. This is the condition under which
  the local model of the trianguline variety is established.

Both conditions are imposed on ordered pairs $`i \ne j`, and both exceptional sets are tested. In
particular genericity implies regularity
({forward}`TauCeti.IsGenericTriangulineParameter.isRegularTriangulineParameter`), but not
conversely: over $`\mathbb{Q}_p` the pair $`(\mu_p, 1)`, with $`\mu_p` the unramified character
sending $`p` to $`p`, is regular but not generic, since $`\varepsilon \mu_p` is the identity
character ({forward}`TauCeti.isRegularTriangulineParameter_unramifiedCharacter_one_iff`,
{forward}`TauCeti.isGenericTriangulineParameter_unramifiedCharacter_one_iff`). Neither condition is
Newton and Thorne's ordered regularity, which only excludes
$`\delta_i / \delta_j = \prod_{\sigma} x_{\sigma}^{a_{\sigma}}`, $`a_{\sigma} \ge 0`, for $`i < j`.

The parameters are indexed by an arbitrary type $`\iota`, in practice {forward_lean}`Fin n`. Both
conditions are vacuous in rank one, depend only on the ratios $`\delta_i / \delta_j`, are inherited
by subfamilies and are invariant under permutation of the indices.

## Main definitions

* {forward}`TauCeti.IsGenericTriangulineParameter` of $`p` and $`\delta`: the tuple $`\delta`
  lies in $`T_0^n`.
* {forward}`TauCeti.IsRegularTriangulineParameter` of $`p` and $`\delta`: the tuple $`\delta`
  lies in $`T_{\mathrm{reg}}^n`.

## Main results

* {forward}`TauCeti.IsGenericTriangulineParameter.isRegularTriangulineParameter`:
  $`T_0^n \subseteq T_{\mathrm{reg}}^n`.
* {forward}`TauCeti.IsRegularTriangulineParameter.ne_normUnitPartCharacter_mul`,
  {forward}`TauCeti.IsGenericTriangulineParameter.ne_normUnitPartCharacter_mul`: in a regular, in
  particular a generic, parameter no entry is $`\varepsilon` times another.
* {forward}`TauCeti.isGenericTriangulineParameter_comp_equiv`,
  {forward}`TauCeti.isRegularTriangulineParameter_comp_equiv`: both conditions are invariant under
  reindexing, in particular under permutations.
* {forward}`TauCeti.isGenericTriangulineParameter_mul_right_iff`,
  {forward}`TauCeti.isRegularTriangulineParameter_mul_right_iff`: both conditions depend only on the
  ratios $`\delta_i / \delta_j`.
* {forward}`TauCeti.isGenericTriangulineParameter_pair_iff`,
  {forward}`TauCeti.isRegularTriangulineParameter_pair_iff`: the conditions for a pair
  $`(\delta_1, \delta_2)`.
* {forward}`TauCeti.isGenericTriangulineParameter_unramifiedCharacter_one_iff`,
  {forward}`TauCeti.isRegularTriangulineParameter_unramifiedCharacter_one_iff`: over
  $`\mathbb{Q}_p`, the pair $`(\mu_a, 1)` is generic exactly when $`a \notin \{1, p, p^{-1}\}` and
  regular exactly when $`a \ne 1`.

## Implementation notes

Division of characters from $`K^x` to $`E^x` (monoid homomorphisms) elaborates through the pointwise
division {name}`MonoidHom.instDiv`, which does not unify at instance transparency with the division
of the group structure {name}`MonoidHom.instCommGroup`. So {tactic}`rw` and {tactic}`simp` cannot
use generic group lemmas about {name}`HDiv.hDiv`, such as {name}`mul_div_mul_right_eq_div`, on these
characters; the proofs apply such lemmas explicitly, with their arguments, instead.

## References

* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.4 (the locus $`T_0^n`) and §3.7 (the locus
  $`T_{\mathrm{reg}}^n`).
* C. Breuil, E. Hellmann and B. Schraen, *Une interprétation modulaire de la variété
  trianguline*, Math. Ann. 367 (2017), §2.2.
* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), Proposition 6.2.8.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {K E : Type*} [Ring K] [Algebra ℚ_[p] K] [CommRing E]
  [Algebra ℚ_[p] E] [Fintype (K →ₐ[ℚ_[p]] E)] {ι : Type*}

/-- A tuple $`\delta = (\delta_i)` of characters of $`K^x` is a *generic parameter*, that is, lies
in the locus $`T_0^n` of Breuil, Hellmann and Schraen, if for all $`i \ne j` neither
$`\delta_i / \delta_j` nor $`\varepsilon \delta_j / \delta_i` is an algebraic character, where
$`\varepsilon = N_{K/\mathbb{Q}_p} |N_{K/\mathbb{Q}_p}|`. -/
def IsGenericTriangulineParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → δ i / δ j ∉ algebraicCharacters ℚ_[p] K E ∧
    normUnitPartCharacter p K E * δ j / δ i ∉ algebraicCharacters ℚ_[p] K E

/-- A tuple $`\delta = (\delta_i)` of characters of $`K^x` is a *regular parameter*, that is, lies
in the locus $`T_{\mathrm{reg}}^n` of Breuil, Hellmann and Schraen, if for all $`i \ne j` and all
nonnegative integers $`a_{\sigma}` the ratio $`\delta_i / \delta_j` is neither
$`\prod_{\sigma} x_{\sigma}^{-a_{\sigma}}` nor
$`\varepsilon \prod_{\sigma} x_{\sigma}^{a_{\sigma}}`, where
$`\varepsilon = N_{K/\mathbb{Q}_p} |N_{K/\mathbb{Q}_p}|`. -/
def IsRegularTriangulineParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
    δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
      δ i / δ j ≠ normUnitPartCharacter p K E * algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))

variable {p}

section Basic

variable {δ : ι → Kˣ →* Eˣ}

/-- Unfolds {name}`IsGenericTriangulineParameter`: for all $`i \ne j` neither $`\delta_i / \delta_j`
nor $`\varepsilon \delta_j / \delta_i` is an algebraic character. -/
theorem isGenericTriangulineParameter_iff :
    IsGenericTriangulineParameter p δ ↔ ∀ ⦃i j : ι⦄, i ≠ j →
      δ i / δ j ∉ algebraicCharacters ℚ_[p] K E ∧
        normUnitPartCharacter p K E * δ j / δ i ∉ algebraicCharacters ℚ_[p] K E :=
  Iff.rfl

/-- Unfolds {name}`IsRegularTriangulineParameter`: for all $`i \ne j` and all nonnegative integers
$`a_{\sigma}` the ratio $`\delta_i / \delta_j` is neither $`\prod_{\sigma} x_{\sigma}^{-a_{\sigma}}`
nor $`\varepsilon \prod_{\sigma} x_{\sigma}^{a_{\sigma}}`. -/
theorem isRegularTriangulineParameter_iff :
    IsRegularTriangulineParameter p δ ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
      δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
        δ i / δ j ≠
          normUnitPartCharacter p K E * algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ)) :=
  Iff.rfl

/-- $`x / y = \varepsilon \chi` gives $`\varepsilon y / x = \varepsilon / (x / y) = \chi^{-1}`. The
group lemmas are applied explicitly because {tactic}`rw` cannot use them on {lean}`Kˣ →* Eˣ` (see
the implementation notes). -/
private theorem mul_div_eq_inv_of_div_eq_mul {ε x y χ : Kˣ →* Eˣ} (h : x / y = ε * χ) :
    ε * y / x = χ⁻¹ :=
  (div_div_eq_mul_div ε x y).symm.trans ((congrArg (ε / ·) h).trans (div_mul_cancel_left ε χ))

/-- *$`T_0^n \subseteq T_{\mathrm{reg}}^n`.* A generic parameter is regular: the regular exceptional
ratios $`\prod_{\sigma} x_{\sigma}^{-a_{\sigma}}` and
$`\varepsilon \prod_{\sigma} x_{\sigma}^{a_{\sigma}}` are among the algebraic characters and their
products with $`\varepsilon`. -/
theorem IsGenericTriangulineParameter.isRegularTriangulineParameter
    (h : IsGenericTriangulineParameter p δ) : IsRegularTriangulineParameter p δ := fun _ _ hij _ ↦
  ⟨fun he ↦ (h hij).1 (he ▸ algebraicCharacter_mem_algebraicCharacters _), fun he ↦ (h hij).2 <|
    -- `δ_i / δ_j = ε χ` gives `ε δ_j / δ_i = χ⁻¹`.
    (mul_div_eq_inv_of_div_eq_mul he).symm ▸ inv_mem (algebraicCharacter_mem_algebraicCharacters _)⟩

/-- The characters of a regular parameter are pairwise distinct. -/
theorem IsRegularTriangulineParameter.injective (h : IsRegularTriangulineParameter p δ) :
    Function.Injective δ := by
  intro i j hδ
  by_contra hij
  refine (h hij 0).1 ?_
  have h0 : (fun σ ↦ -((0 : (K →ₐ[ℚ_[p]] E) → ℕ) σ : ℤ)) = 0 := funext fun _ ↦ by simp
  rw [hδ, h0, algebraicCharacter_zero]
  -- `rw [div_self']` does not fire on `Kˣ →* Eˣ`; see the implementation notes.
  exact div_self' (δ j)

/-- *No entry of a regular parameter is $`\varepsilon` times another*: for $`i \ne j` the ratio
$`\delta_i / \delta_j` is not $`\varepsilon`. -/
theorem IsRegularTriangulineParameter.ne_normUnitPartCharacter_mul
    (h : IsRegularTriangulineParameter p δ) {i j : ι} (hij : i ≠ j) :
    δ i ≠ normUnitPartCharacter p K E * δ j := by
  intro he
  refine (h hij 0).2 ?_
  have h0 : (fun σ ↦ ((0 : (K →ₐ[ℚ_[p]] E) → ℕ) σ : ℤ)) = 0 := funext fun _ ↦ by simp
  rw [he, h0, algebraicCharacter_zero]
  -- `rw [mul_div_cancel_right]` does not fire on `Kˣ →* Eˣ`; see the implementation notes.
  exact (mul_div_cancel_right (normUnitPartCharacter p K E) (δ j)).trans
    (mul_one (normUnitPartCharacter p K E)).symm

/-- *No entry of a generic parameter is $`\varepsilon` times another*: for $`i \ne j` the ratio
$`\delta_i / \delta_j` is not $`\varepsilon`. -/
theorem IsGenericTriangulineParameter.ne_normUnitPartCharacter_mul
    (h : IsGenericTriangulineParameter p δ) {i j : ι} (hij : i ≠ j) :
    δ i ≠ normUnitPartCharacter p K E * δ j :=
  h.isRegularTriangulineParameter.ne_normUnitPartCharacter_mul hij

/-- The characters of a generic parameter are pairwise distinct. -/
theorem IsGenericTriangulineParameter.injective (h : IsGenericTriangulineParameter p δ) :
    Function.Injective δ :=
  h.isRegularTriangulineParameter.injective

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
generic. -/
theorem isGenericTriangulineParameter_of_subsingleton [Subsingleton ι] (δ : ι → Kˣ →* Eˣ) :
    IsGenericTriangulineParameter p δ :=
  fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
regular. -/
theorem isRegularTriangulineParameter_of_subsingleton [Subsingleton ι] (δ : ι → Kˣ →* Eˣ) :
    IsRegularTriangulineParameter p δ :=
  (isGenericTriangulineParameter_of_subsingleton δ).isRegularTriangulineParameter

/-- Genericity passes to subfamilies along injective reindexings. -/
theorem IsGenericTriangulineParameter.comp (h : IsGenericTriangulineParameter p δ) {ι' : Type*}
    {f : ι' → ι} (hf : Function.Injective f) : IsGenericTriangulineParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

/-- Regularity passes to subfamilies along injective reindexings. -/
theorem IsRegularTriangulineParameter.comp (h : IsRegularTriangulineParameter p δ) {ι' : Type*}
    {f : ι' → ι} (hf : Function.Injective f) : IsRegularTriangulineParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

variable (δ) in
/-- *Genericity is invariant under permutation.* Reindexing a tuple along a bijection, in
particular permuting its entries, does not change whether it is generic. -/
theorem isGenericTriangulineParameter_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsGenericTriangulineParameter p (δ ∘ e) ↔ IsGenericTriangulineParameter p δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

variable (δ) in
/-- *Regularity is invariant under permutation.* Reindexing a tuple along a bijection, in
particular permuting its entries, does not change whether it is regular. -/
theorem isRegularTriangulineParameter_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsRegularTriangulineParameter p (δ ∘ e) ↔ IsRegularTriangulineParameter p δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

variable (δ) in
/-- Genericity depends only on the ratios $`\delta_i / \delta_j`: twisting every entry by a common
character {lean}`χ` does not change it. -/
@[simp]
theorem isGenericTriangulineParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsGenericTriangulineParameter p (fun i ↦ δ i * χ) ↔ IsGenericTriangulineParameter p δ := by
  have h₁ (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  have h₂ (i j : ι) : normUnitPartCharacter p K E * (δ j * χ) / (δ i * χ) =
      normUnitPartCharacter p K E * δ j / δ i :=
    -- `rw`/`simp` cannot use `mul_div_mul_right_eq_div` here; see the implementation notes.
    (congrArg (· / (δ i * χ)) (mul_assoc (normUnitPartCharacter p K E) (δ j) χ).symm).trans
      (mul_div_mul_right_eq_div (normUnitPartCharacter p K E * δ j) (δ i) χ)
  simp only [IsGenericTriangulineParameter, h₁, h₂]

variable (δ) in
/-- Regularity depends only on the ratios $`\delta_i / \delta_j`: twisting every entry by a common
character {lean}`χ` does not change it. -/
@[simp]
theorem isRegularTriangulineParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsRegularTriangulineParameter p (fun i ↦ δ i * χ) ↔ IsRegularTriangulineParameter p δ := by
  have h (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  simp only [IsRegularTriangulineParameter, h]

end Basic

section Pair

/-- *Generic pairs.* A pair $`(\delta_1, \delta_2)` is generic exactly when neither
$`\delta_1 / \delta_2` nor $`\varepsilon \delta_2 / \delta_1` nor $`\varepsilon \delta_1 / \delta_2`
is an algebraic character. Since the algebraic characters form a group, the condition on
$`\delta_2 / \delta_1` coincides with the one on $`\delta_1 / \delta_2`. -/
theorem isGenericTriangulineParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsGenericTriangulineParameter p ![δ₁, δ₂] ↔
      δ₁ / δ₂ ∉ algebraicCharacters ℚ_[p] K E ∧
        normUnitPartCharacter p K E * δ₂ / δ₁ ∉ algebraicCharacters ℚ_[p] K E ∧
          normUnitPartCharacter p K E * δ₁ / δ₂ ∉ algebraicCharacters ℚ_[p] K E := by
  have hinv : δ₂ / δ₁ ∈ algebraicCharacters ℚ_[p] K E ↔ δ₁ / δ₂ ∈ algebraicCharacters ℚ_[p] K E :=
    Subgroup.div_mem_comm_iff (H := algebraicCharacters ℚ_[p] K E)
  simp only [IsGenericTriangulineParameter, Fin.forall_fin_two, ne_eq, not_true_eq_false,
    false_imp_iff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_ne_one, not_false_eq_true, forall_const, one_ne_zero, true_and,
    and_true, hinv]
  tauto

/-- *Regular pairs.* A pair $`(\delta_1, \delta_2)` is regular exactly when, for all nonnegative
integers $`a_{\sigma}`, neither $`\delta_1 / \delta_2` nor $`\delta_2 / \delta_1` is
$`\prod_{\sigma} x_{\sigma}^{-a_{\sigma}}` or $`\varepsilon \prod_{\sigma} x_{\sigma}^{a_{\sigma}}`.
-/
theorem isRegularTriangulineParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsRegularTriangulineParameter p ![δ₁, δ₂] ↔
      ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
        (δ₁ / δ₂ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
          δ₁ / δ₂ ≠ normUnitPartCharacter p K E *
            algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))) ∧
        (δ₂ / δ₁ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
          δ₂ / δ₁ ≠ normUnitPartCharacter p K E *
            algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))) := by
  simp only [IsRegularTriangulineParameter, Fin.forall_fin_two, ne_eq, not_true_eq_false,
    false_imp_iff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_ne_one, not_false_eq_true, forall_const, one_ne_zero, true_and,
    and_true]
  exact ⟨fun h a ↦ ⟨h.1 a, h.2 a⟩, fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2⟩⟩

/-- If $`\delta_2 / \delta_1` is an algebraic character, the pair $`(\delta_1, \delta_2)` is not
generic: the ordered condition on $`\delta_1 / \delta_2` already detects the reversed ratio. -/
theorem not_isGenericTriangulineParameter_pair_of_div_mem {δ₁ δ₂ : Kˣ →* Eˣ}
    (h : δ₂ / δ₁ ∈ algebraicCharacters ℚ_[p] K E) : ¬IsGenericTriangulineParameter p ![δ₁, δ₂] := by
  rw [isGenericTriangulineParameter_pair_iff]
  exact fun h' ↦ h'.1 ((Subgroup.div_mem_comm_iff (H := algebraicCharacters ℚ_[p] K E)).mp h)

/-- A pair whose ratio is $`\varepsilon` is not regular. -/
theorem not_isRegularTriangulineParameter_pair_normUnitPartCharacter_mul (δ : Kˣ →* Eˣ) :
    ¬IsRegularTriangulineParameter p ![normUnitPartCharacter p K E * δ, δ] :=
  fun h ↦ h.ne_normUnitPartCharacter_mul (i := 0) (j := 1) zero_ne_one (by simp)

/-- A pair whose ratio is $`\varepsilon` is not generic. -/
theorem not_isGenericTriangulineParameter_pair_normUnitPartCharacter_mul (δ : Kˣ →* Eˣ) :
    ¬IsGenericTriangulineParameter p ![normUnitPartCharacter p K E * δ, δ] :=
  fun h ↦ not_isRegularTriangulineParameter_pair_normUnitPartCharacter_mul δ
    h.isRegularTriangulineParameter

end Pair

section Padic

/-! ### Unramified pairs over $`\mathbb{Q}_p`

Over $`K = E = \mathbb{Q}_p` the algebraic characters are the powers $`x \mapsto x^m`. A character
of $`\mathbb{Q}_p^x` sending $`p` to $`c` and every $`u \in \mathbb{Z}_p^x` to $`u^n` is algebraic
exactly when $`c = p^n` ({name}`TauCeti.mem_algebraicCharacters_padic_iff`). This decides the
genericity and regularity of the pairs $`(\mu_a, 1)`, where $`\mu_a` is the unramified character
sending $`p` to $`a`. The values at $`p` and on $`\mathbb{Z}_p^x` of the four ratios involved are
recorded once below; on $`\mathbb{Z}_p^x` the unramified character is kept folded, so that
{name}`TauCeti.unramifiedCharacter_padicIntUnitsInclusion` applies. -/

/-- $`\mu_a / 1` sends {lean}`p` to {lean}`a` and is trivial on $`\mathbb{Z}_p^x`. -/
private theorem unramifiedCharacter_div_one_values (a : ℚ_[p]ˣ) :
    ((unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1) (padicPrimeUnit p) = a ∧
      ∀ u : ℤ_[p]ˣ, ((unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1)
        (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (0 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- $`1 / \mu_a` sends {lean}`p` to $`a^{-1}` and is trivial on $`\mathbb{Z}_p^x`. -/
private theorem one_div_unramifiedCharacter_values (a : ℚ_[p]ˣ) :
    (1 / (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ)) (padicPrimeUnit p) = a⁻¹ ∧
      ∀ u : ℤ_[p]ˣ, (1 / (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ))
        (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (0 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- $`\varepsilon \cdot 1 / \mu_a` sends {lean}`p` to $`a^{-1}` and is the identity on
$`\mathbb{Z}_p^x`. -/
private theorem normUnitPartCharacter_mul_one_div_unramifiedCharacter_values (a : ℚ_[p]ˣ) :
    (normUnitPartCharacter p ℚ_[p] ℚ_[p] * 1 / (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ))
        (padicPrimeUnit p) = a⁻¹ ∧
      ∀ u : ℤ_[p]ˣ, (normUnitPartCharacter p ℚ_[p] ℚ_[p] * 1 /
        (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ)) (padicIntUnitsInclusion p u) =
          padicIntUnitsInclusion p u ^ (1 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- $`\varepsilon \mu_a / 1` sends {lean}`p` to {lean}`a` and is the identity on $`\mathbb{Z}_p^x`.
-/
private theorem normUnitPartCharacter_mul_unramifiedCharacter_div_one_values (a : ℚ_[p]ˣ) :
    (normUnitPartCharacter p ℚ_[p] ℚ_[p] * (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1)
        (padicPrimeUnit p) = a ∧
      ∀ u : ℤ_[p]ˣ, (normUnitPartCharacter p ℚ_[p] ℚ_[p] *
        (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1) (padicIntUnitsInclusion p u) =
          padicIntUnitsInclusion p u ^ (1 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- If $`\varepsilon y / x` is the identity on $`\mathbb{Z}_p^x`, then $`x / y` is not
$`\varepsilon` times an algebraic character $`t \mapsto t^k` with $`k \ge 0`: that would make
$`\varepsilon y / x` the character $`t \mapsto t^{-k}`, which is not the identity on
$`\mathbb{Z}_p^x`. -/
private theorem div_ne_normUnitPartCharacter_mul_algebraicCharacter {x y : ℚ_[p]ˣ →* ℚ_[p]ˣ}
    {c : ℚ_[p]ˣ} (hp : (normUnitPartCharacter p ℚ_[p] ℚ_[p] * y / x) (padicPrimeUnit p) = c)
    (hu : ∀ u : ℤ_[p]ˣ, (normUnitPartCharacter p ℚ_[p] ℚ_[p] * y / x)
      (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (1 : ℤ))
    (m : (ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p]) → ℕ) :
    x / y ≠ normUnitPartCharacter p ℚ_[p] ℚ_[p] *
      algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] (fun σ ↦ (m σ : ℤ)) := by
  intro he
  have he' := mul_div_eq_inv_of_div_eq_mul he
  rw [← algebraicCharacter_neg] at he'
  have := ((eq_algebraicCharacter_padic_iff hp hu _).1 he').1
  simp only [Pi.neg_apply] at this
  omega

/-- *Generic unramified pairs over $`\mathbb{Q}_p`.* The pair $`(\mu_a, 1)`, where $`\mu_a` is the
unramified character $`x \mapsto a^v(x)` of $`\mathbb{Q}_p^x`, is generic exactly when {lean}`a` is
none of $`1`, {lean}`p` and $`p^{-1}`. -/
theorem isGenericTriangulineParameter_unramifiedCharacter_one_iff (a : ℚ_[p]ˣ) :
    IsGenericTriangulineParameter p ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ↔
      a ≠ 1 ∧ a ≠ padicPrimeUnit p ∧ a ≠ (padicPrimeUnit p)⁻¹ := by
  have h₁ := unramifiedCharacter_div_one_values a
  have h₂ := normUnitPartCharacter_mul_one_div_unramifiedCharacter_values a
  have h₃ := normUnitPartCharacter_mul_unramifiedCharacter_div_one_values a
  rw [isGenericTriangulineParameter_pair_iff, mem_algebraicCharacters_padic_iff h₁.1 h₁.2,
    mem_algebraicCharacters_padic_iff h₂.1 h₂.2, mem_algebraicCharacters_padic_iff h₃.1 h₃.2,
    zpow_zero, zpow_one, inv_eq_iff_eq_inv]
  tauto

/-- *Regular unramified pairs over $`\mathbb{Q}_p`.* The pair $`(\mu_a, 1)`, where $`\mu_a` is the
unramified character $`x \mapsto a^v(x)` of $`\mathbb{Q}_p^x`, is regular exactly when $`a \ne 1`.
-/
theorem isRegularTriangulineParameter_unramifiedCharacter_one_iff (a : ℚ_[p]ˣ) :
    IsRegularTriangulineParameter p ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ↔
      a ≠ 1 := by
  refine ⟨fun h ha ↦ zero_ne_one (h.injective (MonoidHom.ext fun x ↦ by simp [ha])), fun ha ↦ ?_⟩
  have h₁ := unramifiedCharacter_div_one_values a
  have h₂ := normUnitPartCharacter_mul_one_div_unramifiedCharacter_values a
  have h₃ := one_div_unramifiedCharacter_values a
  have h₄ := normUnitPartCharacter_mul_unramifiedCharacter_div_one_values a
  rw [isRegularTriangulineParameter_pair_iff]
  intro m
  -- Each exceptional ratio would force the exponent `k = m (ofId)` of `x` to be `0` or `-1`.
  refine ⟨⟨fun he ↦ ha ?_, fun he ↦ ?_⟩, ⟨fun he ↦ ha ?_, fun he ↦ ?_⟩⟩
  · -- `μ_a = x ^ (-k)` forces `k = 0` and `a = 1`.
    simpa using ((eq_algebraicCharacter_padic_iff h₁.1 h₁.2 _).1 he).2
  · -- `μ_a = ε x ^ k` would give `ε μ_a⁻¹ = x ^ (-k)`, of exponent `1`.
    exact div_ne_normUnitPartCharacter_mul_algebraicCharacter h₂.1 h₂.2 m he
  · -- `μ_a⁻¹ = x ^ (-k)` forces `k = 0` and `a⁻¹ = 1`.
    simpa using ((eq_algebraicCharacter_padic_iff h₃.1 h₃.2 _).1 he).2
  · -- `μ_a⁻¹ = ε x ^ k` would give `ε μ_a = x ^ (-k)`, of exponent `1`.
    exact div_ne_normUnitPartCharacter_mul_algebraicCharacter h₄.1 h₄.2 m he

/-- *$`T_0^n` is strictly smaller than $`T_{\mathrm{reg}}^n`, regular half.* Over $`\mathbb{Q}_p`,
the pair $`(\mu_p, 1)` is regular; it is not generic by
{forward}`TauCeti.not_isGenericTriangulineParameter_unramifiedCharacter_padicPrimeUnit`. -/
theorem isRegularTriangulineParameter_unramifiedCharacter_padicPrimeUnit :
    IsRegularTriangulineParameter p
      ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p) : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] := by
  rw [isRegularTriangulineParameter_unramifiedCharacter_one_iff]
  intro h
  have h' := congrArg Units.val h
  rw [coe_padicPrimeUnit, Units.val_one] at h'
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h')

/-- *$`T_0^n` is strictly smaller than $`T_{\mathrm{reg}}^n`, non-generic half.* Over
$`\mathbb{Q}_p`, the pair $`(\mu_p, 1)` is not generic, since $`\varepsilon \mu_p` is the identity
character; it is regular by
{name}`TauCeti.isRegularTriangulineParameter_unramifiedCharacter_padicPrimeUnit`. -/
theorem not_isGenericTriangulineParameter_unramifiedCharacter_padicPrimeUnit :
    ¬IsGenericTriangulineParameter p
      ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p) : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] := by
  rw [isGenericTriangulineParameter_unramifiedCharacter_one_iff]
  exact fun h ↦ h.2.1 rfl

end Padic

end TauCeti
