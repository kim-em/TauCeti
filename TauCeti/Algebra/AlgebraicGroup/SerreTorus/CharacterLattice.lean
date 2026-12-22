/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Embeddings
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.GaloisLattice.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The character lattice of the Serre torus of a CM field

Let $`L` be a CM field, $`\mathbb{Q}^{\mathrm{al}}` the algebraic closure of $`\mathbb{Q}`, and
$`E = \operatorname{Hom}_{\mathbb{Q}}(L, \mathbb{Q}^{\mathrm{al}})` its set of embeddings, on which
$`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})` acts by postcomposition and complex
conjugation $`c` of $`L` acts by precomposition, $`\varphi \mapsto \varphi \circ c`. The *Serre
torus* $`S^L` is the $`\mathbb{Q}`-torus whose character lattice is the Galois sublattice of the
permutation lattice $`\mathbb{Z}[E]`
```
X^*(S^L) = {χ ∈ ℤ[E] | (σ - 1)(c + 1) χ = 0 for every σ ∈ Gal(ℚ^al/ℚ)}.
```
Since $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})` acts transitively on $`E`, the
condition says that the sum $`\chi(\varphi) + \chi(\varphi \circ c)` of the coefficients on each
conjugate pair of embeddings is a constant, the *weight* of $`\chi`.

This file constructs that lattice as an integral Galois lattice over $`\mathbb{Q}`, together with
the functional $`\chi \mapsto \chi(\iota_0)` attached to an embedding
$`\iota_0 : L \to \mathbb{Q}^{\mathrm{al}}`. This functional is the universal cocharacter $`\mu^L`
of $`S^L`: it is fixed by the stabilizer of $`\iota_0`, and with the lift $`\tau` of complex
conjugation it satisfies $`(\sigma - 1)(\tau + 1) \mu^L = 0`. Conversely, a functional $`\mu` on any
integral $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`-representation $`M` with these
two properties is $`\mu^L \circ f` for a unique equivariant $`f : M \to X^*(S^L)`. Through the
anti-equivalence between tori and Galois lattices this is the universal property of $`(S^L, \mu^L)`
among $`\mathbb{Q}`-tori with a cocharacter defined over $`\iota_0(L)` satisfying the Serre
relation.

## Main definitions

* {forward}`TauCeti.SerreTorus.conjEmbedding` $`L`: the involution
  $`\varphi \mapsto \varphi \circ c` of $`E`.
* {forward}`TauCeti.SerreTorus.conj` $`L`: the induced involution of $`\mathbb{Z}[E]`.
* {forward}`TauCeti.SerreTorus.characterSubrep` $`L`: the sublattice $`X^*(S^L)` of
  $`\mathbb{Z}[E]`.
* {forward}`TauCeti.SerreTorus.characterLattice` $`L`: $`X^*(S^L)` as an object of
  {forward_lean (ns := TauCeti.SerreTorus)}`GaloisLatticeCat ℚ`.
* {forward}`TauCeti.SerreTorus.weight` $`L`: the weight $`X^*(S^L) \to \mathbb{Z}`.
* {forward}`TauCeti.SerreTorus.universalCocharacter` applied to L and ι₀: the functional
  $`\chi \mapsto \chi(\iota_0)` on $`X^*(S^L)`.
* {forward}`TauCeti.SerreTorus.lift` applied to ρ, ι₀, τ and μ: the equivariant map from a
  representation $`\rho` to $`X^*(S^L)` attached to a functional $`\mu` satisfying the Serre
  relation.

## Main results

* {forward}`TauCeti.SerreTorus.mem_characterSubrep_iff`: $`\chi \in X^*(S^L)` exactly when the sums
  $`\chi(\varphi) + \chi(\varphi \circ c)` are all equal.
* {forward}`TauCeti.SerreTorus.mem_characterSubrep_iff_forall_smul`: equivalently, $`(c + 1) \chi`
  is fixed by every $`\sigma \in \operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`, which is
  the defining relation of Milne and Shih.
* {forward}`TauCeti.SerreTorus.characterSubrep_eq_top_of_finrank_eq_two`: for an imaginary quadratic
  field $`X^*(S^L)` is the whole permutation lattice $`\mathbb{Z}[E]`, the character lattice of
  $`\operatorname{Res}_{L/\mathbb{Q}} \mathbb{G}_m`.
* {forward}`TauCeti.SerreTorus.universalCocharacter_add_dual_eq_weight`: $`\mu^L + \tau \mu^L` is
  the weight.
* {forward}`TauCeti.SerreTorus.universalCocharacter_comp_lift` and
  {forward}`TauCeti.SerreTorus.eq_lift`: the universal property of $`\mu^L`;
  {forward}`TauCeti.SerreTorus.eq_of_universalCocharacter_comp_eq` is its uniqueness half, with no
  hypothesis on the cocharacter;
  {forward}`TauCeti.SerreTorus.dual_universalCocharacter_comp_of_smul_eq` and
  {forward}`TauCeti.SerreTorus.dual_universalCocharacter_comp_add_dual` show that its hypotheses are
  necessary.

## References

* J. S. Milne and K.-y. Shih, _Langlands's construction of the Taniyama group_, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, equations (1.1)–(1.3),
  pp. 230–232.
* J. S. Milne, _Complex multiplication_ (2006), Chapter I, §5, _The Serre group_.
-/

public section

open NumberField MonoidAlgebra

namespace TauCeti.SerreTorus

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

/-- The involution $`\varphi \mapsto \varphi \circ c` of the embeddings of a CM field {lean}`L` into
$`\mathbb{Q}^{\mathrm{al}}`, where $`c` is the complex conjugation of {lean}`L`. -/
noncomputable def conjEmbedding (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) : L →ₐ[ℚ] AlgebraicClosure ℚ :=
  φ.comp ((IsCMField.complexConj L).restrictScalars ℚ).toAlgHom

variable {L}

@[simp]
theorem conjEmbedding_apply (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) (x : L) :
    conjEmbedding L φ x = φ (IsCMField.complexConj L x) :=
  (rfl)

/-- Conjugating an embedding twice gives it back. -/
@[simp]
theorem conjEmbedding_conjEmbedding (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    conjEmbedding L (conjEmbedding L φ) = φ := by
  ext x
  simp

theorem conjEmbedding_involutive : Function.Involutive (conjEmbedding L) :=
  conjEmbedding_conjEmbedding

/-- Conjugation of embeddings commutes with the Galois action. -/
@[simp]
theorem conjEmbedding_smul (σ : Field.absoluteGaloisGroup ℚ) (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    conjEmbedding L (σ • φ) = σ • conjEmbedding L φ :=
  (Field.absoluteGaloisGroup.smul_algHom_comp σ φ _).symm

/-- No embedding of a CM field is fixed by complex conjugation. -/
theorem conjEmbedding_ne (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) : conjEmbedding L φ ≠ φ := by
  intro h
  apply IsCMField.complexConj_ne_one L
  ext x
  exact φ.injective (by simpa using DFunLike.congr_fun h x)

variable (L)

/-- The involution of $`\mathbb{Z}[E]` induced by complex conjugation of the embeddings. -/
noncomputable def conj : ℤ[L →ₐ[ℚ] AlgebraicClosure ℚ] →ₗ[ℤ] ℤ[L →ₐ[ℚ] AlgebraicClosure ℚ] :=
  mapDomainLinearMap ℤ ℤ (conjEmbedding L)

variable {L}

@[simp]
theorem coeff_conj (χ : ℤ[L →ₐ[ℚ] AlgebraicClosure ℚ]) (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    (conj L χ).coeff φ = χ.coeff (conjEmbedding L φ) := by
  rw [conj, coeff_mapDomainLinearMap, ← conjEmbedding_conjEmbedding φ,
    Finsupp.mapDomain_apply_of_injective conjEmbedding_involutive.injective,
    conjEmbedding_conjEmbedding]

variable (L)

/-- The character lattice of the Serre torus $`S^L`, as a subrepresentation of the permutation
lattice $`\mathbb{Z}[E]`: the characters $`\chi` whose sums $`\chi(\varphi) + \chi(\varphi \circ c)`
over conjugate pairs of embeddings are all equal. See {forward}`mem_characterSubrep_iff_forall_smul`
for the equivalent relation $`(\sigma - 1)(c + 1) \chi = 0` of Milne and Shih. -/
noncomputable def characterSubrep :
    Subrepresentation (Representation.ofMulAction ℤ (Field.absoluteGaloisGroup ℚ)
      (L →ₐ[ℚ] AlgebraicClosure ℚ)) where
  toSubmodule :=
    { carrier := {χ | ∃ w : ℤ, ∀ φ, χ.coeff φ + χ.coeff (conjEmbedding L φ) = w}
      add_mem' := by
        rintro χ ψ ⟨v, hv⟩ ⟨w, hw⟩
        exact ⟨v + w, fun φ ↦ by simp only [coeff_add, add_apply, ← hv φ, ← hw φ]; ring⟩
      zero_mem' := ⟨0, fun φ ↦ by simp⟩
      smul_mem' := by
        rintro n χ ⟨w, hw⟩
        exact ⟨n * w, fun φ ↦ by simp [← hw φ, mul_add]⟩ }
  apply_mem_toSubmodule := by
    rintro σ χ ⟨w, hw⟩
    exact ⟨w, fun φ ↦ by
      simp only [Representation.coeff_ofMulAction, ← conjEmbedding_smul, hw]⟩

variable {L}

/-- A character lies in $`X^*(S^L)` exactly when the sums $`\chi(\varphi) + \chi(\varphi \circ c)`
over conjugate pairs of embeddings all take the same value $`w`. -/
theorem mem_characterSubrep_iff {χ : ℤ[L →ₐ[ℚ] AlgebraicClosure ℚ]} :
    χ ∈ characterSubrep L ↔ ∃ w : ℤ, ∀ φ, χ.coeff φ + χ.coeff (conjEmbedding L φ) = w :=
  Iff.rfl

/-- *The Serre relation.* A character lies in $`X^*(S^L)` exactly when $`(c + 1) \chi` is fixed by
every element of $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`, that is, when
$`(\sigma - 1)(c + 1) \chi = 0` for every $`\sigma`.
-/
theorem mem_characterSubrep_iff_forall_smul {χ : ℤ[L →ₐ[ℚ] AlgebraicClosure ℚ]} :
    χ ∈ characterSubrep L ↔
      ∀ σ : Field.absoluteGaloisGroup ℚ,
        Representation.ofMulAction ℤ _ _ σ (χ + conj L χ) = χ + conj L χ := by
  rw [mem_characterSubrep_iff]
  constructor
  · rintro ⟨w, hw⟩ σ
    ext φ
    simp only [Representation.coeff_ofMulAction, coeff_add, coeff_conj, add_apply,
      hw]
  · intro h
    obtain ⟨φ₀⟩ := (inferInstance : Nonempty (L →ₐ[ℚ] AlgebraicClosure ℚ))
    refine ⟨χ.coeff φ₀ + χ.coeff (conjEmbedding L φ₀), fun φ ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) φ₀ φ
    have := congr_arg (fun ψ ↦ ψ.coeff (σ • φ₀)) (h σ)
    simpa [Representation.coeff_ofMulAction] using this.symm

/-- $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})` acts on the coefficients of a
character of $`S^L` through its action on the embeddings. -/
theorem coeff_toRepresentation_apply (σ : Field.absoluteGaloisGroup ℚ)
    (χ : (characterSubrep L).toSubmodule) (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    ((characterSubrep L).toRepresentation σ χ).val.coeff φ = χ.val.coeff (σ⁻¹ • φ) :=
  Representation.coeff_ofMulAction σ χ.val φ

variable (L)

-- The body is exposed so that the representation of `characterLattice L` is
-- `(characterSubrep L).toRepresentation` by definition: equivariant maps into it, as in
-- `TauCeti.SerreTorus.homEquiv`, are stated against that representation.
/-- *The character lattice of the Serre torus* $`S^L`, as an integral Galois lattice over
$`\mathbb{Q}`. -/
@[expose] noncomputable def characterLattice : GaloisLatticeCat ℚ where
  obj := Rep.of (characterSubrep L).toRepresentation
  property := by
    refine (galoisLatticeProperty_iff _ _).2
      ⟨⟨inferInstanceAs (Module.Free ℤ (characterSubrep L).toSubmodule),
        inferInstanceAs (Module.Finite ℤ (characterSubrep L).toSubmodule)⟩, fun χ ↦ ?_⟩
    have := Representation.isSmooth_ofMulAction (A := ℤ)
      fun φ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ φ.isOpen_stabilizer_absoluteGaloisGroup
    exact Representation.IsSmooth.isOpen_stabilizer (ρ := (characterSubrep L).toRepresentation) χ

/-- The underlying module of {lean}`characterLattice L` is {lean}`characterSubrep L`. -/
theorem characterLattice_obj :
    (characterLattice L).obj = Rep.of (characterSubrep L).toRepresentation :=
  (rfl)

/-- *The weight* of a character of $`S^L`: the common value of the sums
$`\chi(\varphi) + \chi(\varphi \circ c)`. -/
noncomputable def weight : (characterSubrep L).toSubmodule →ₗ[ℤ] ℤ :=
  let φ₀ := Classical.arbitrary (L →ₐ[ℚ] AlgebraicClosure ℚ)
  (FunLike.evalLinearMap ℤ ((L →ₐ[ℚ] AlgebraicClosure ℚ) →₀ ℤ) φ₀ +
      FunLike.evalLinearMap ℤ ((L →ₐ[ℚ] AlgebraicClosure ℚ) →₀ ℤ) (conjEmbedding L φ₀)) ∘ₗ
    (coeffLinearEquiv ℤ).toLinearMap ∘ₗ (characterSubrep L).toSubmodule.subtype

variable {L}

/-- The sum of the coefficients of a character of $`S^L` on each conjugate pair of embeddings is
its weight. -/
theorem coeff_add_coeff_conjEmbedding (χ : (characterSubrep L).toSubmodule)
    (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    χ.val.coeff φ + χ.val.coeff (conjEmbedding L φ) = weight L χ := by
  obtain ⟨w, hw⟩ := χ.property
  simp [weight, hw]

/-- The weight is invariant under $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`. -/
@[simp]
theorem weight_apply_toRepresentation (σ : Field.absoluteGaloisGroup ℚ)
    (χ : (characterSubrep L).toSubmodule) :
    weight L ((characterSubrep L).toRepresentation σ χ) = weight L χ := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (L →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← coeff_add_coeff_conjEmbedding _ φ, ← coeff_add_coeff_conjEmbedding _ (σ⁻¹ • φ)]
  simp

/-- *$`S^L` of an imaginary quadratic field.* If $`[L : \mathbb{Q}] = 2`, every character satisfies
the Serre relation, so $`X^*(S^L)` is the whole permutation lattice $`\mathbb{Z}[E]`, the character
lattice of $`\operatorname{Res}_{L/\mathbb{Q}} \mathbb{G}_m`. -/
theorem characterSubrep_eq_top_of_finrank_eq_two (h : Module.finrank ℚ L = 2) :
    characterSubrep L = ⊤ := by
  classical
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (L →ₐ[ℚ] AlgebraicClosure ℚ))
  have hcard : Fintype.card (L →ₐ[ℚ] AlgebraicClosure ℚ) = 2 := by
    rw [AlgHom.card, h]
  -- The two embeddings are `φ₀` and its conjugate.
  have hpair : ∀ φ, φ = φ₀ ∨ φ = conjEmbedding L φ₀ := by
    intro φ
    by_contra! hne
    have : ({φ₀, conjEmbedding L φ₀, φ} : Finset _).card ≤ 2 :=
      hcard ▸ Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simpa [eq_comm] using
        ⟨(conjEmbedding_ne φ₀).symm, hne.1.symm⟩),
      Finset.card_pair (Ne.symm hne.2)] at this
    omega
  refine eq_top_iff.2 fun χ _ ↦ ⟨χ.coeff φ₀ + χ.coeff (conjEmbedding L φ₀), fun φ ↦ ?_⟩
  rcases hpair φ with rfl | rfl
  · rfl
  · rw [conjEmbedding_conjEmbedding, add_comm]

variable (L) in
/-- *The universal cocharacter* $`\mu^L` of $`S^L` attached to an embedding
$`\iota_0 : L \to \mathbb{Q}^{\mathrm{al}}`, as the functional $`\chi \mapsto \chi(\iota_0)` on the
character lattice. -/
noncomputable def universalCocharacter (ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    Module.Dual ℤ (characterSubrep L).toSubmodule :=
  FunLike.evalLinearMap ℤ ((L →ₐ[ℚ] AlgebraicClosure ℚ) →₀ ℤ) ι₀ ∘ₗ
    (coeffLinearEquiv ℤ).toLinearMap ∘ₗ (characterSubrep L).toSubmodule.subtype

@[simp]
theorem universalCocharacter_apply (ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ)
    (χ : (characterSubrep L).toSubmodule) :
    universalCocharacter L ι₀ χ = χ.val.coeff ι₀ :=
  (rfl)

/-- The universal cocharacter is defined over $`\iota_0(L)`: it is fixed by the stabilizer of
{lean}`ι₀`. -/
theorem dual_universalCocharacter_of_smul_eq {ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ}
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : σ • ι₀ = ι₀) :
    (characterSubrep L).toRepresentation.dual σ (universalCocharacter L ι₀) =
      universalCocharacter L ι₀ := by
  ext χ
  simp only [Representation.dual_apply_apply, universalCocharacter_apply,
    coeff_toRepresentation_apply, inv_inv, hσ]

/-- *The weight relation.* If $`\tau \in \operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`
lifts complex conjugation along {lean}`ι₀`, then $`\mu^L + \tau \mu^L` is the weight. Since the
weight is $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`-invariant, $`\mu^L` satisfies
the Serre relation $`(\sigma - 1)(\tau + 1) \mu^L = 0`. -/
theorem universalCocharacter_add_dual_eq_weight {ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ}
    {τ : Field.absoluteGaloisGroup ℚ} (hτ : τ • ι₀ = conjEmbedding L ι₀) :
    universalCocharacter L ι₀ +
        (characterSubrep L).toRepresentation.dual τ (universalCocharacter L ι₀) =
      weight L := by
  ext χ
  simp only [LinearMap.add_apply, Representation.dual_apply_apply, universalCocharacter_apply,
    coeff_toRepresentation_apply, inv_inv, hτ]
  exact coeff_add_coeff_conjEmbedding χ ι₀

/-- The weight is fixed by the contragredient action of
$`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`. -/
theorem dual_weight (σ : Field.absoluteGaloisGroup ℚ) :
    (characterSubrep L).toRepresentation.dual σ (weight L) = weight L := by
  ext χ
  simp only [Representation.dual_apply_apply, weight_apply_toRepresentation]

section lift

/-! ### The universal property of the universal cocharacter -/

variable {M : Type*} [AddCommGroup M] [Module ℤ M]
  (ρ : Representation ℤ (Field.absoluteGaloisGroup ℚ) M)
  {ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ} {τ : Field.absoluteGaloisGroup ℚ} {μ : Module.Dual ℤ M}

/-- Auxiliary construction for {forward}`lift`: the vector of $`\mathbb{Z}[E]` attached to $`m : M`
by a functional {lean}`μ`, whose coefficient at $`\sigma \cdot \iota_0` is $`\mu(\sigma^{-1} m)` for
a choice of such $`\sigma`. -/
private noncomputable def liftAux (ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ) (μ : Module.Dual ℤ M) :
    M →ₗ[ℤ] ℤ[L →ₐ[ℚ] AlgebraicClosure ℚ] :=
  (coeffFunLinearEquiv ℤ).symm.toLinearMap ∘ₗ
    LinearMap.pi fun φ ↦
      μ ∘ₗ ρ (MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) ι₀ φ).choose⁻¹

omit [IsCMField L] in
/-- The coefficient of {name}`liftAux` at {lean}`φ`, in terms of the chosen element carrying
{lean}`ι₀` to {lean}`φ`. -/
private theorem liftAux_coeff (ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ) (μ : Module.Dual ℤ M) (m : M)
    (φ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    (liftAux ρ ι₀ μ m).coeff φ =
      μ (ρ (MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) ι₀ φ).choose⁻¹ m) := by
  simp [liftAux]

omit [IsCMField L] in
/-- If {lean}`μ` is fixed by the stabilizer of {lean}`ι₀`, the coefficient of {name}`liftAux` at
$`\sigma \cdot \iota_0` is $`\mu(\sigma^{-1} m)` for every {lean}`σ`, not only for the chosen one.
-/
private theorem coeff_liftAux (hstab : ∀ σ, σ • ι₀ = ι₀ → ρ.dual σ μ = μ)
    (σ : Field.absoluteGaloisGroup ℚ) (m : M) :
    (liftAux ρ ι₀ μ m).coeff (σ • ι₀) = μ (ρ σ⁻¹ m) := by
  have hs := (MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) ι₀ (σ • ι₀)).choose_spec
  have h := LinearMap.congr_fun (hstab (σ⁻¹ * _) (by rw [mul_smul, hs, inv_smul_smul])) (ρ σ⁻¹ m)
  simp only [Representation.dual_apply_apply, mul_inv_rev, inv_inv, ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel_right] at h
  rw [liftAux_coeff, h]

omit [IsCMField L] in
/-- {name}`liftAux` is equivariant. -/
private theorem liftAux_apply (hstab : ∀ σ, σ • ι₀ = ι₀ → ρ.dual σ μ = μ)
    (g : Field.absoluteGaloisGroup ℚ) (m : M) :
    liftAux ρ ι₀ μ (ρ g m) = Representation.ofMulAction ℤ _ _ g (liftAux ρ ι₀ μ m) := by
  ext φ
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) ι₀ φ
  simp [Representation.coeff_ofMulAction, smul_smul, coeff_liftAux ρ hstab]

/-- Under the Serre relation, {name}`liftAux` takes values in the Serre character lattice: the pair
of embeddings $`\sigma \cdot \iota_0` and $`\sigma \cdot \tau \cdot \iota_0` contributes
$`(\mu + \tau \mu)(\sigma^{-1} m)`, which the relation makes independent of $`\sigma`. -/
private theorem liftAux_mem (hτ : τ • ι₀ = conjEmbedding L ι₀)
    (hstab : ∀ σ, σ • ι₀ = ι₀ → ρ.dual σ μ = μ)
    (hrel : ∀ σ, ρ.dual σ (μ + ρ.dual τ μ) = μ + ρ.dual τ μ) (m : M) :
    liftAux ρ ι₀ μ m ∈ characterSubrep L := by
  refine ⟨(μ + ρ.dual τ μ) m, fun φ ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) ι₀ φ
  have h := LinearMap.congr_fun (hrel σ) m
  simp only [Representation.dual_apply_apply, LinearMap.add_apply] at h ⊢
  simpa [← hτ, smul_smul, coeff_liftAux ρ hstab] using h

variable (ι₀ τ μ) in
/-- *The map to the Serre character lattice* attached to a functional {lean}`μ` on an integral
$`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})`-representation {lean}`M` that is fixed by
the stabilizer of {lean}`ι₀` and satisfies the Serre relation $`(\sigma - 1)(\tau + 1) \mu = 0` for
a lift {lean}`τ` of complex conjugation. Its value at $`m` has coefficient $`\mu(\sigma^{-1} m)` at
$`\sigma \cdot \iota_0`; see {forward}`coeff_lift`. -/
noncomputable def lift (hτ : τ • ι₀ = conjEmbedding L ι₀)
    (hstab : ∀ σ, σ • ι₀ = ι₀ → ρ.dual σ μ = μ)
    (hrel : ∀ σ, ρ.dual σ (μ + ρ.dual τ μ) = μ + ρ.dual τ μ) :
    ρ.IntertwiningMap (characterSubrep L).toRepresentation :=
  LinearMap.intertwiningMap_of_isIntertwiningMap ρ (characterSubrep L).toRepresentation
    (LinearMap.codRestrict (characterSubrep L).toSubmodule (liftAux ρ ι₀ μ)
      (liftAux_mem ρ hτ hstab hrel))
    fun g m ↦ Subtype.ext (liftAux_apply ρ hstab g m)

variable (hτ : τ • ι₀ = conjEmbedding L ι₀) (hstab : ∀ σ, σ • ι₀ = ι₀ → ρ.dual σ μ = μ)
  (hrel : ∀ σ, ρ.dual σ (μ + ρ.dual τ μ) = μ + ρ.dual τ μ)

/-- The coefficient of {name}`lift` at the embedding $`\sigma \cdot \iota_0` is
$`\mu(\sigma^{-1} m)`. -/
theorem coeff_lift (σ : Field.absoluteGaloisGroup ℚ) (m : M) :
    (lift ρ ι₀ τ μ hτ hstab hrel m).val.coeff (σ • ι₀) = μ (ρ σ⁻¹ m) :=
  coeff_liftAux ρ hstab σ m

/-- *The universal property, existence.* {lean}`μ` factors through the universal cocharacter along
{name}`lift`. -/
@[simp]
theorem universalCocharacter_comp_lift :
    universalCocharacter L ι₀ ∘ₗ (lift ρ ι₀ τ μ hτ hstab hrel).toLinearMap = μ := by
  ext m
  simpa using coeff_lift ρ hτ hstab hrel 1 m

/-- *The universal property, uniqueness.* An equivariant map to the Serre character lattice is
determined by its composite with the universal cocharacter, since
$`\operatorname{Gal}(\mathbb{Q}^{\mathrm{al}}/\mathbb{Q})` acts transitively on the embeddings. -/
theorem eq_of_universalCocharacter_comp_eq
    {f g : ρ.IntertwiningMap (characterSubrep L).toRepresentation}
    (h : universalCocharacter L ι₀ ∘ₗ f.toLinearMap = universalCocharacter L ι₀ ∘ₗ g.toLinearMap) :
    f = g := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ Subtype.ext ?_)
  ext φ
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Field.absoluteGaloisGroup ℚ) ι₀ φ
  simpa [Representation.IntertwiningMap.isIntertwining] using LinearMap.congr_fun h (ρ σ⁻¹ m)

/-- The equivariant map {name}`lift` is the only one whose composite with the universal cocharacter
is {lean}`μ`. -/
theorem eq_lift (f : ρ.IntertwiningMap (characterSubrep L).toRepresentation)
    (hf : universalCocharacter L ι₀ ∘ₗ f.toLinearMap = μ) :
    f = lift ρ ι₀ τ μ hτ hstab hrel :=
  eq_of_universalCocharacter_comp_eq ρ <|
    hf.trans (universalCocharacter_comp_lift ρ hτ hstab hrel).symm

/-- *The universal property, necessity.* The composite of the universal cocharacter with an
equivariant map is fixed by the stabilizer of {lean}`ι₀`. -/
theorem dual_universalCocharacter_comp_of_smul_eq
    (f : ρ.IntertwiningMap (characterSubrep L).toRepresentation)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : σ • ι₀ = ι₀) :
    ρ.dual σ (universalCocharacter L ι₀ ∘ₗ f.toLinearMap) =
      universalCocharacter L ι₀ ∘ₗ f.toLinearMap := by
  have h := (Representation.IsIntertwiningMap.dualMap ⟨f.isIntertwining⟩).isIntertwining σ
    (universalCocharacter L ι₀)
  simp only [LinearMap.dualMap_apply', dual_universalCocharacter_of_smul_eq hσ] at h
  exact h.symm

/-- *The universal property, necessity.* The composite of the universal cocharacter with an
equivariant map satisfies the Serre relation. -/
theorem dual_universalCocharacter_comp_add_dual
    (f : ρ.IntertwiningMap (characterSubrep L).toRepresentation)
    (hτ : τ • ι₀ = conjEmbedding L ι₀) (σ : Field.absoluteGaloisGroup ℚ) :
    ρ.dual σ (universalCocharacter L ι₀ ∘ₗ f.toLinearMap +
        ρ.dual τ (universalCocharacter L ι₀ ∘ₗ f.toLinearMap)) =
      universalCocharacter L ι₀ ∘ₗ f.toLinearMap +
        ρ.dual τ (universalCocharacter L ι₀ ∘ₗ f.toLinearMap) := by
  have h := (Representation.IsIntertwiningMap.dualMap ⟨f.isIntertwining⟩).isIntertwining
  simp only [LinearMap.dualMap_apply'] at h
  rw [← h, ← LinearMap.add_comp, universalCocharacter_add_dual_eq_weight hτ, ← h, dual_weight]

end lift

end TauCeti.SerreTorus
