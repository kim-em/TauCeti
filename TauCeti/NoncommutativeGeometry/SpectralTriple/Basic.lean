/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.CommutatorDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommutatorDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral triples

A (unital) _spectral triple_ $`(A, H, D)` consists of a Hilbert space $`H`, a unital
$`*`-representation $`\pi : A \to B(H)`, and a self-adjoint operator $`D`, a partially defined
$`\mathbb{C}`-linear map ({name}`LinearPMap`) from $`H` to $`H`, with compact resolvent such that
$`\pi(a)` preserves $`D(D)` and $`[D, \pi(a)]` extends to a bounded operator on $`H`. An _even_
spectral triple adds a self-adjoint unitary grading $`\gamma` commuting with $`\pi` and
anticommuting with $`D` on $`D(D)`.

## Main definitions & results

* {forward}`TauCeti.SpectralTriple`, {forward}`TauCeti.EvenSpectralTriple`: odd and even spectral
  triples.
* {forward}`TauCeti.SpectralTriple.separableSpace`: $`H` is automatically separable.
* {forward}`TauCeti.SpectralTriple.commutator`,
  {forward (full := TauCeti.SpectralTriple.commutator_mul)}`commutator_mul`,
  {forward (full := TauCeti.SpectralTriple.commutator_star)}`commutator_star`,
  {forward (full := TauCeti.SpectralTriple.sylvesterEquation_commutator)}`sylvesterEquation_commutator`:
  the $`\mathbb{C}`-linear derivation $`a \mapsto [D, \pi(a)]`, its Sylvester equation, and
  graph-norm bounds
  ({forward (full := TauCeti.SpectralTriple.norm_operator_rep_le)}`norm_operator_rep_le`). It is the
  commutator derivation {name}`LinearPMap.commutator` of $`D` evaluated at $`\pi(a)`
  ({forward (full := TauCeti.SpectralTriple.operator_commutator_rep)}`operator_commutator_rep`).
* {forward (full := TauCeti.SpectralTriple.conj)}`SpectralTriple.conj`,
  {forward (full := TauCeti.SpectralTriple.comap)}`SpectralTriple.comap`,
  {forward (full := TauCeti.SpectralTriple.ofFiniteDimensional)}`SpectralTriple.ofFiniteDimensional`
  (and their even counterparts): unitary transport, algebra pullback, and finite-dimensional
  triples.

## References

* A. Connes, _Noncommutative Geometry_, Academic Press (1994), Chapter IV, §2.
* J. M. Gracia-Bondía, J. C. Várilly, H. Figueroa, _Elements of Noncommutative Geometry_,
  Birkhäuser (2001), Chapter 10.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

variable (A : Type*) [Semiring A] [Algebra ℂ A] [Star A]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An odd (unital) *spectral triple* over the complex $`*`-algebra {lean}`A` on the Hilbert space
{lean}`H`: a unital $`*`-representation {forward (full := TauCeti.SpectralTriple.rep)}`rep` of
{lean}`A` by bounded operators on {lean}`H` and an unbounded self-adjoint operator
{forward (full := TauCeti.SpectralTriple.operator)}`operator` (Connes' $`D`) with compact resolvent
such that every $`\pi(a)` preserves the domain of $`D` and the commutator $`[D, \pi(a)]` extends
from $`D(D)` to a bounded operator on {lean}`H`.

Because $`D` is self-adjoint with compact resolvent, {lean}`H` is automatically separable
({forward}`SpectralTriple.separableSpace`). -/
@[ext]
structure SpectralTriple where
  /-- The unital $`*`-representation $`\pi` of {lean}`A` by bounded operators on {lean}`H`. -/
  rep : A →⋆ₐ[ℂ] H →L[ℂ] H
  /-- The unbounded Dirac operator $`D` of the spectral triple. -/
  operator : H →ₗ.[ℂ] H
  isSelfAdjoint_operator : IsSelfAdjoint operator
  hasCompactResolvent_operator : operator.HasCompactResolvent
  exists_bounded_commutator (a : A) :
    ∃ C : H →L[ℂ] H, LinearPMap.SylvesterEquation operator operator (rep a) C

/-- An *even spectral triple* over {lean}`A` on {lean}`H`: a spectral triple together with a grading
$`\gamma`, a self-adjoint unitary involution of {lean}`H` that commutes with the representation
$`\pi`, preserves the domain of $`D`, and anticommutes with $`D` on its domain. -/
@[ext]
structure EvenSpectralTriple extends SpectralTriple A H where
  /-- The grading operator $`\gamma`. -/
  grading : H →L[ℂ] H
  isSelfAdjoint_grading : IsSelfAdjoint grading
  grading_mul_grading : grading * grading = 1
  commute_grading_rep (a : A) : Commute grading (rep a)
  grading_mem_domain {x : H} (hx : x ∈ operator.domain) : grading x ∈ operator.domain
  grading_apply_operator (x : operator.domain) :
    grading (operator x) = -operator ⟨grading x, grading_mem_domain x.property⟩

variable {A H}

/-! ### Odd spectral triples -/

namespace SpectralTriple

variable (S : SpectralTriple A H)

/-- Every operator $`\pi(a)` in the representation preserves the domain of $`D`. -/
theorem rep_mem_domain (a : A) {x : H} (hx : x ∈ S.operator.domain) :
    S.rep a x ∈ S.operator.domain :=
  (S.exists_bounded_commutator a).choose_spec.mapsTo_domain ⟨x, hx⟩

/-- The domain of the Dirac operator of a spectral triple is dense in {lean}`H`. -/
theorem dense_domain : Dense (S.operator.domain : Set H) :=
  S.isSelfAdjoint_operator.dense_domain

/-- The Hilbert space of a spectral triple is automatically separable. -/
theorem separableSpace (S : SpectralTriple A H) : TopologicalSpace.SeparableSpace H :=
  S.isSelfAdjoint_operator.separableSpace_of_hasCompactResolvent S.hasCompactResolvent_operator

/-- Two bounded operators from {lean}`H` to a normed space that agree on the domain of
{lean}`S.operator` are equal. -/
theorem ext_of_eqOn_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : H →L[ℂ] E} (h : ∀ x ∈ S.operator.domain, T₁ x = T₂ x) : T₁ = T₂ :=
  ContinuousLinearMap.ext <| congrFun <| Continuous.ext_on S.dense_domain
    T₁.continuous T₂.continuous h

/-- Every $`\pi(a)` lies in the domain of the commutator derivation $`\delta_D = [D, \cdot]`. -/
theorem rep_mem_commutatorDomain (a : A) : S.rep a ∈ S.operator.commutatorDomain :=
  LinearPMap.mem_commutatorDomain_iff.2 (S.exists_bounded_commutator a)

/-- The canonical bounded extension $`a \mapsto [D, \pi(a)]` of the commutator with $`D`, as a
$`\mathbb{C}`-linear map {lean}`A →ₗ[ℂ] (H →L[ℂ] H)`: the commutator derivation
{name}`LinearPMap.commutator` of $`D` evaluated at $`\pi(a)`. -/
def commutator : A →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a := S.operator.commutator (S.rep a)
  map_add' a b := by
    rw [map_add]
    exact LinearPMap.commutator_add S.dense_domain (S.rep_mem_commutatorDomain a)
      (S.rep_mem_commutatorDomain b)
  map_smul' c a := by
    rw [map_smul]
    exact LinearPMap.commutator_smul S.dense_domain c (S.rep_mem_commutatorDomain a)

/-- The commutator derivation of $`D` at $`\pi(a)` is the canonical commutator $`[D, \pi(a)]`. -/
@[simp]
theorem operator_commutator_rep (a : A) : S.operator.commutator (S.rep a) = S.commutator a := by
  rfl

/-- The canonical commutator {lean}`S.commutator a` solves the domain-aware Sylvester equation
$`D \pi(a) - \pi(a) D = [D, \pi(a)]`. -/
theorem sylvesterEquation_commutator (a : A) :
    LinearPMap.SylvesterEquation S.operator S.operator (S.rep a) (S.commutator a) :=
  LinearPMap.sylvesterEquation_commutator (S.rep_mem_commutatorDomain a)

/-- On the domain of $`D`, {lean}`S.commutator a` agrees with $`D (\pi(a) x) - \pi(a) (D x)`. -/
theorem commutator_apply_domain (a : A) (x : S.operator.domain) :
    S.operator ⟨S.rep a x, S.rep_mem_domain a x.property⟩ - S.rep a (S.operator x) =
      S.commutator a x :=
  (S.sylvesterEquation_commutator a).equation x

/-- Rewritten form of {name}`commutator_apply_domain`:
$`D (\pi(a) x) = \pi(a) (D x) + [D, \pi(a)] x`. -/
theorem operator_rep_apply (a : A) (x : S.operator.domain) :
    S.operator ⟨S.rep a x, S.rep_mem_domain a x.property⟩ =
      S.rep a (S.operator x) + S.commutator a x :=
  eq_add_of_sub_eq' (S.commutator_apply_domain a x)

/-- Uniqueness of the bounded commutator extension: any bounded operator agreeing with
$`[D, \pi(a)]` on $`D(D)` equals {lean}`S.commutator a`. -/
theorem eq_commutator_of_domain {a : A} {C : H →L[ℂ] H}
    (hC : ∀ x : S.operator.domain,
      S.operator ⟨S.rep a x, S.rep_mem_domain a x.property⟩ - S.rep a (S.operator x) = C x) :
    C = S.commutator a :=
  LinearPMap.SylvesterEquation.eq_of_dense ⟨fun x ↦ S.rep_mem_domain a x.property, hC⟩
    (S.sylvesterEquation_commutator a) S.dense_domain

/-- The commutator of $`D` with the unit $`\pi(1) = 1` vanishes. -/
@[simp]
theorem commutator_one : S.commutator 1 = 0 := by
  rw [← S.operator_commutator_rep, map_one]
  exact LinearPMap.commutator_one S.dense_domain

/-- *Leibniz rule.* The commutator map satisfies
$`[D, \pi(a b)] = [D, \pi(a)] \pi(b) + \pi(a) [D, \pi(b)]`. -/
theorem commutator_mul (a b : A) :
    S.commutator (a * b) = S.commutator a * S.rep b + S.rep a * S.commutator b := by
  rw [← S.operator_commutator_rep, ← S.operator_commutator_rep, ← S.operator_commutator_rep,
    map_mul]
  exact LinearPMap.commutator_mul S.dense_domain (S.rep_mem_commutatorDomain a)
    (S.rep_mem_commutatorDomain b)

/-- *Adjoint identity.* For every $`a : A`, $`[D, \pi(a^*)] = -[D, \pi(a)]^*`. -/
theorem commutator_star (a : A) :
    S.commutator (star a) = -star (S.commutator a) := by
  rw [← S.operator_commutator_rep, ← S.operator_commutator_rep, map_star]
  exact LinearPMap.commutator_star S.isSelfAdjoint_operator _

/-- Taking the adjoint preserves the norm of the commutator $`[D, \pi(a)]`. -/
@[simp]
theorem norm_commutator_star (a : A) : ‖S.commutator (star a)‖ = ‖S.commutator a‖ := by
  rw [S.commutator_star, norm_neg, ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.norm_map]

/-! #### Graph-norm estimates -/

/-- Pointwise bound on $`\|D (\pi(a) x)\|` in terms of $`\|D x\|` and $`\|x\|`. -/
theorem norm_operator_rep_le (a : A) (x : S.operator.domain) :
    ‖S.operator ⟨S.rep a x, S.rep_mem_domain a x.property⟩‖ ≤
      ‖S.rep a‖ * ‖S.operator x‖ + ‖S.commutator a‖ * ‖(x : H)‖ := by
  rw [S.operator_rep_apply a x]
  exact (norm_add_le _ _).trans
    (add_le_add ((S.rep a).le_opNorm _) ((S.commutator a).le_opNorm _))

/-- $`\mathcal{l}^1` graph-norm bound: $`\pi(a)` acts boundedly on $`D(D)` with norm at most
$`\|\pi(a)\| + \|[D, \pi(a)]\|`. -/
theorem norm_rep_add_norm_operator_rep_le (a : A) (x : S.operator.domain) :
    ‖S.rep a x‖ + ‖S.operator ⟨S.rep a x, S.rep_mem_domain a x.property⟩‖ ≤
      (‖S.rep a‖ + ‖S.commutator a‖) * (‖(x : H)‖ + ‖S.operator x‖) := by
  have h1 : ‖S.rep a x‖ ≤ ‖S.rep a‖ * ‖(x : H)‖ := (S.rep a).le_opNorm _
  have h2 := S.norm_operator_rep_le a x
  have h3 : 0 ≤ ‖S.commutator a‖ * ‖S.operator x‖ := by positivity
  linarith

/-- Hilbert graph-norm bound:
$`\|\pi(a) x\|^2 + \|D(\pi(a) x)\|^2 \le 2 (\|\pi(a)\|^2 + \|[D, \pi(a)]\|^2)(\|x\|^2 + \|D x\|^2)`.
-/
theorem norm_sq_add_norm_operator_sq_rep_le (a : A) (x : S.operator.domain) :
    ‖S.rep a x‖ ^ 2 + ‖S.operator ⟨S.rep a x, S.rep_mem_domain a x.property⟩‖ ^ 2 ≤
      2 * (‖S.rep a‖ ^ 2 + ‖S.commutator a‖ ^ 2) * (‖(x : H)‖ ^ 2 + ‖S.operator x‖ ^ 2) := by
  have h1sq := pow_le_pow_left₀ (norm_nonneg _) ((S.rep a).le_opNorm (x : H)) 2
  have h2sq := pow_le_pow_left₀ (norm_nonneg _) (S.norm_operator_rep_le a x) 2
  nlinarith [sq_nonneg (‖S.rep a‖ * ‖S.operator x‖ - ‖S.commutator a‖ * ‖(x : H)‖),
    sq_nonneg (‖S.rep a‖ * ‖(x : H)‖), sq_nonneg (‖S.commutator a‖ * ‖S.operator x‖)]

/-! #### Unitary equivalence -/

section Conj

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private theorem conj_sylvesterEquation (U : H ≃ₗᵢ[ℂ] H') (a : A) :
    LinearPMap.SylvesterEquation (S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H'))
      (S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H'))
      (U.conjStarAlgEquiv (S.rep a)) (U.conjStarAlgEquiv (S.commutator a)) where
  mapsTo_domain y :=
    LinearPMap.conjStarAlgEquiv_mem_conj_domain U S.operator (S.rep_mem_domain a) y.property
  equation y := by
    rw [LinearPMap.conj_apply_conjStarAlgEquiv U S.operator (S.rep_mem_domain a) y,
      LinearPMap.conjStarAlgEquiv_apply_conj U S.operator (S.rep a) y, ← map_sub,
      S.commutator_apply_domain a ⟨U.symm y, _⟩, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- *Unitary equivalence.* The spectral triple on {lean}`H'` obtained by transporting {lean}`S`
along the unitary {lean}`U : H ≃ₗᵢ[ℂ] H'`, with representation $`U \pi(a) U^*` and Dirac operator
$`U D U^*`. -/
def conj (U : H ≃ₗᵢ[ℂ] H') : SpectralTriple A H' where
  rep := U.conjStarAlgEquiv.toStarAlgHom.comp S.rep
  operator := S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')
  isSelfAdjoint_operator := S.isSelfAdjoint_operator.conj U
  hasCompactResolvent_operator :=
    (LinearPMap.hasCompactResolvent_conj_iff (U : H ≃L[ℂ] H')).2 S.hasCompactResolvent_operator
  exists_bounded_commutator a :=
    ⟨U.conjStarAlgEquiv (S.commutator a), S.conj_sylvesterEquation U a⟩

@[simp]
theorem conj_rep_apply (U : H ≃ₗᵢ[ℂ] H') (a : A) :
    (S.conj U).rep a = U.conjStarAlgEquiv (S.rep a) := by rfl

@[simp]
theorem conj_operator (U : H ≃ₗᵢ[ℂ] H') :
    (S.conj U).operator = S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H') := by rfl

@[simp]
theorem conj_commutator (U : H ≃ₗᵢ[ℂ] H') (a : A) :
    (S.conj U).commutator a = U.conjStarAlgEquiv (S.commutator a) :=
  ((S.conj U).eq_commutator_of_domain (S.conj_sylvesterEquation U a).equation).symm

/-- Transporting back along the inverse unitary recovers the original spectral triple. -/
@[simp]
theorem conj_conj_symm (U : H ≃ₗᵢ[ℂ] H') : (S.conj U).conj U.symm = S := by
  ext1
  · ext1 a; simp [← LinearIsometryEquiv.symm_conjStarAlgEquiv]
  · simp

/-- Transporting along the inverse unitary and then along {lean}`U` recovers the original triple. -/
@[simp]
theorem conj_symm_conj (U : H' ≃ₗᵢ[ℂ] H) : (S.conj U.symm).conj U = S := by
  simpa using S.conj_conj_symm U.symm

/-- Transporting along the identity unitary does nothing. -/
@[simp]
theorem conj_refl : S.conj (LinearIsometryEquiv.refl ℂ H) = S := by
  have hrefl : ((LinearIsometryEquiv.refl ℂ H : H ≃L[ℂ] H) : H ≃ₗ[ℂ] H) =
      LinearEquiv.refl ℂ H := by
    ext x; simp
  ext1
  · ext1 a; simp
  · rw [conj_operator, hrefl, LinearPMap.conj_refl]

/-- Transporting along {lean}`U` and then along {lean}`V` is transporting along their composite. -/
theorem conj_trans {H'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
    [CompleteSpace H''] (U : H ≃ₗᵢ[ℂ] H') (V : H' ≃ₗᵢ[ℂ] H'') :
    (S.conj U).conj V = S.conj (U.trans V) := by
  ext1
  · ext1 a; ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  · simp [conj_operator, ← LinearPMap.conj_trans]

end Conj

/-! #### Algebra pullback -/

section Comap

variable {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]

/-- *Algebra pullback.* Restricting the representation of a spectral triple along a unital
$`*`-algebra homomorphism {lean}`φ : B →⋆ₐ[ℂ] A` yields a spectral triple over {lean}`B` with the
same Dirac operator. -/
def comap (φ : B →⋆ₐ[ℂ] A) : SpectralTriple B H where
  rep := S.rep.comp φ
  operator := S.operator
  isSelfAdjoint_operator := S.isSelfAdjoint_operator
  hasCompactResolvent_operator := S.hasCompactResolvent_operator
  exists_bounded_commutator b := S.exists_bounded_commutator (φ b)

@[simp]
theorem comap_rep (φ : B →⋆ₐ[ℂ] A) : (S.comap φ).rep = S.rep.comp φ := by rfl

@[simp]
theorem comap_operator (φ : B →⋆ₐ[ℂ] A) : (S.comap φ).operator = S.operator := by rfl

@[simp]
theorem comap_commutator (φ : B →⋆ₐ[ℂ] A) (b : B) :
    (S.comap φ).commutator b = S.commutator (φ b) := by
  refine ((S.comap φ).sylvesterEquation_commutator b).eq_of_dense ?_ (S.comap φ).dense_domain
  rw [comap_operator, comap_rep, StarAlgHom.comp_apply]
  exact S.sylvesterEquation_commutator (φ b)

@[simp]
theorem comap_id : S.comap (StarAlgHom.id ℂ A) = S := by
  ext1
  · simp only [comap_rep, StarAlgHom.comp_id]
  · simp only [comap_operator]

theorem comap_comp {C : Type*} [Semiring C] [Algebra ℂ C] [Star C]
    (φ : B →⋆ₐ[ℂ] A) (ψ : C →⋆ₐ[ℂ] B) : (S.comap φ).comap ψ = S.comap (φ.comp ψ) := by
  ext1
  · simp only [comap_rep, StarAlgHom.comp_assoc]
  · simp only [comap_operator]

theorem comap_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (φ : B →⋆ₐ[ℂ] A) : (S.conj U).comap φ = (S.comap φ).conj U := by
  ext1
  · ext1 b; simp only [comap_rep, StarAlgHom.comp_apply, conj_rep_apply]
  · simp only [comap_operator, conj_operator]

end Comap

/-! #### Finite-dimensional spectral triples -/

/-- On a finite-dimensional Hilbert space every self-adjoint bounded operator has compact
resolvent and bounded commutators, so every unital $`*`-representation and self-adjoint operator
form a spectral triple. -/
def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) : SpectralTriple A H where
  rep := π
  operator := (D : H →ₗ[ℂ] H).toPMap ⊤
  isSelfAdjoint_operator := LinearPMap.isSelfAdjoint_toPMap_top hD
  hasCompactResolvent_operator := hD.hasCompactResolvent_toPMap_top_iff.2 ‹_›
  exists_bounded_commutator a :=
    ⟨D * π a - π a * D, LinearPMap.SylvesterEquation.toPMap_top rfl⟩

@[simp]
theorem ofFiniteDimensional_rep [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) : (ofFiniteDimensional π D hD).rep = π := by rfl

@[simp]
theorem ofFiniteDimensional_operator [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) :
    (ofFiniteDimensional π D hD).operator = (D : H →ₗ[ℂ] H).toPMap ⊤ := by rfl

/-- The Dirac operator of a finite-dimensional spectral triple acts as the bounded operator
{lean}`D`. -/
theorem ofFiniteDimensional_operator_apply [FiniteDimensional ℂ H]
    (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (x : (ofFiniteDimensional π D hD).operator.domain) :
    (ofFiniteDimensional π D hD).operator x = D x :=
  -- Holds by definition of `ofFiniteDimensional`.
  LinearMap.toPMap_apply (D : H →ₗ[ℂ] H) ⊤ x

@[simp]
theorem ofFiniteDimensional_commutator [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (a : A) :
    (ofFiniteDimensional π D hD).commutator a = D * π a - π a * D :=
  ((ofFiniteDimensional π D hD).eq_commutator_of_domain fun _ ↦ by
    simp [ofFiniteDimensional_operator_apply, ContinuousLinearMap.mul_def]).symm

end SpectralTriple

/-! ### Even spectral triples -/

namespace EvenSpectralTriple

variable (S : EvenSpectralTriple A H)

/-- The grading of an even spectral triple equals its adjoint. -/
@[simp]
theorem star_grading : star S.grading = S.grading :=
  S.isSelfAdjoint_grading.star_eq

/-- The grading of an even spectral triple is an involution: $`\gamma(\gamma(x)) = x`. -/
@[simp]
theorem grading_grading (x : H) : S.grading (S.grading x) = x := by
  simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun S.grading_mul_grading x

/-- The grading maps the domain of $`D` onto itself:
$`\gamma(\operatorname{Dom} D) = \operatorname{Dom} D`. -/
@[simp]
theorem grading_mem_domain_iff {x : H} :
    S.grading x ∈ S.operator.domain ↔ x ∈ S.operator.domain :=
  ⟨fun hx ↦ S.grading_grading x ▸ S.grading_mem_domain hx, S.grading_mem_domain⟩

/-- The grading $`\gamma` of an even spectral triple as a unitary {lean}`H ≃ₗᵢ[ℂ] H`. -/
def gradingUnitary : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨S.grading, Unitary.mem_iff.2
    ⟨by rw [star_grading, grading_mul_grading], by rw [star_grading, grading_mul_grading]⟩⟩

@[simp]
theorem gradingUnitary_apply (x : H) : S.gradingUnitary x = S.grading x := by
  rfl

/-- The grading unitary is its own inverse. -/
@[simp]
theorem symm_gradingUnitary : S.gradingUnitary.symm = S.gradingUnitary :=
  LinearIsometryEquiv.ext fun x ↦ S.gradingUnitary.injective (by simp)

/-- The grading of an even spectral triple anticommutes with every commutator $`[D, \pi(a)]`. -/
theorem grading_mul_commutator (a : A) :
    S.grading * S.commutator a = -(S.commutator a * S.grading) := by
  refine S.toSpectralTriple.ext_of_eqOn_domain fun y hy ↦ ?_
  have hcomm (z : H) : S.grading (S.rep a z) = S.rep a (S.grading z) := by
    simpa [ContinuousLinearMap.mul_def] using
      congrArg (fun T : H →L[ℂ] H ↦ T z) (S.commute_grading_rep a).eq
  have hmem : (⟨S.grading (S.rep a y), S.grading_mem_domain (S.rep_mem_domain a hy)⟩ :
      S.operator.domain) = ⟨S.rep a (S.grading y), S.rep_mem_domain a (S.grading_mem_domain hy)⟩ :=
    Subtype.ext (hcomm y)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply]
  rw [← S.commutator_apply_domain a ⟨y, hy⟩,
    ← S.commutator_apply_domain a ⟨S.grading y, S.grading_mem_domain hy⟩,
    map_sub, S.grading_apply_operator ⟨S.rep a y, S.rep_mem_domain a hy⟩, hmem,
    hcomm (S.operator ⟨y, hy⟩), S.grading_apply_operator ⟨y, hy⟩, map_neg]
  abel

section Conj

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private theorem conj_grading_apply_operator (U : H ≃ₗᵢ[ℂ] H')
    (y : (S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).domain) :
    (U.conjStarAlgEquiv S.grading) (S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H') y) =
      -(S.operator.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')
        ⟨U.conjStarAlgEquiv S.grading y,
          LinearPMap.conjStarAlgEquiv_mem_conj_domain U S.operator S.grading_mem_domain
            y.property⟩) := by
  rw [LinearPMap.conjStarAlgEquiv_apply_conj, LinearPMap.conj_apply_conjStarAlgEquiv,
    S.grading_apply_operator, map_neg]

/-- *Unitary equivalence*, even version: the grading is transported to $`U \gamma U^*`. -/
def conj (U : H ≃ₗᵢ[ℂ] H') : EvenSpectralTriple A H' where
  toSpectralTriple := S.toSpectralTriple.conj U
  grading := U.conjStarAlgEquiv S.grading
  isSelfAdjoint_grading := S.isSelfAdjoint_grading.map U.conjStarAlgEquiv
  grading_mul_grading := by rw [← map_mul, S.grading_mul_grading, map_one]
  commute_grading_rep a := by
    rw [SpectralTriple.conj_rep_apply]
    exact (S.commute_grading_rep a).map U.conjStarAlgEquiv
  grading_mem_domain hy :=
    LinearPMap.conjStarAlgEquiv_mem_conj_domain U S.operator S.grading_mem_domain hy
  grading_apply_operator := S.conj_grading_apply_operator U

@[simp]
theorem conj_toSpectralTriple (U : H ≃ₗᵢ[ℂ] H') :
    (S.conj U).toSpectralTriple = S.toSpectralTriple.conj U := by rfl

@[simp]
theorem conj_grading (U : H ≃ₗᵢ[ℂ] H') :
    (S.conj U).grading = U.conjStarAlgEquiv S.grading := by rfl

/-- Transporting back along the inverse unitary recovers the original even spectral triple. -/
@[simp]
theorem conj_conj_symm (U : H ≃ₗᵢ[ℂ] H') : (S.conj U).conj U.symm = S := by
  ext1
  · ext1 a; simp
  · simp
  · simp [← LinearIsometryEquiv.symm_conjStarAlgEquiv]

/-- Transporting along the inverse unitary and then along {lean}`U` recovers the original triple. -/
@[simp]
theorem conj_symm_conj (U : H' ≃ₗᵢ[ℂ] H) : (S.conj U.symm).conj U = S := by
  simpa using S.conj_conj_symm U.symm

/-- Transporting along the identity unitary does nothing. -/
@[simp]
theorem conj_refl : S.conj (LinearIsometryEquiv.refl ℂ H) = S := by
  ext1
  · ext1 a; simp
  · simp
  · simp

/-- Transporting along {lean}`U` and then along {lean}`V` is transporting along their composite. -/
theorem conj_trans {H'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
    [CompleteSpace H''] (U : H ≃ₗᵢ[ℂ] H') (V : H' ≃ₗᵢ[ℂ] H'') :
    (S.conj U).conj V = S.conj (U.trans V) := by
  ext1
  · ext1 a; ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  · simp [SpectralTriple.conj_operator, ← LinearPMap.conj_trans]
  · ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

end Conj

section Comap

variable {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]

/-- *Algebra pullback*, even version: restricts the representation along {lean}`φ : B →⋆ₐ[ℂ] A`
while keeping the Dirac operator and grading unchanged. -/
def comap (φ : B →⋆ₐ[ℂ] A) : EvenSpectralTriple B H where
  toSpectralTriple := S.toSpectralTriple.comap φ
  grading := S.grading
  isSelfAdjoint_grading := S.isSelfAdjoint_grading
  grading_mul_grading := S.grading_mul_grading
  commute_grading_rep b := S.commute_grading_rep (φ b)
  grading_mem_domain hx := S.grading_mem_domain hx
  grading_apply_operator x := S.grading_apply_operator x

@[simp]
theorem comap_toSpectralTriple (φ : B →⋆ₐ[ℂ] A) :
    (S.comap φ).toSpectralTriple = S.toSpectralTriple.comap φ := by rfl

@[simp]
theorem comap_grading (φ : B →⋆ₐ[ℂ] A) : (S.comap φ).grading = S.grading := by rfl

@[simp]
theorem comap_id : S.comap (StarAlgHom.id ℂ A) = S := by
  ext1
  · simp only [comap_toSpectralTriple, SpectralTriple.comap_id]
  · simp only [comap_toSpectralTriple, SpectralTriple.comap_id]
  · rw [comap_grading]

theorem comap_comp {C : Type*} [Semiring C] [Algebra ℂ C] [Star C]
    (φ : B →⋆ₐ[ℂ] A) (ψ : C →⋆ₐ[ℂ] B) : (S.comap φ).comap ψ = S.comap (φ.comp ψ) := by
  ext1
  · simp only [comap_toSpectralTriple, SpectralTriple.comap_comp]
  · simp only [comap_toSpectralTriple, SpectralTriple.comap_comp]
  · rw [comap_grading, comap_grading, comap_grading]

theorem comap_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (φ : B →⋆ₐ[ℂ] A) : (S.conj U).comap φ = (S.comap φ).conj U := by
  ext1
  · simp only [comap_toSpectralTriple, conj_toSpectralTriple, SpectralTriple.comap_conj]
  · simp only [comap_toSpectralTriple, conj_toSpectralTriple, SpectralTriple.comap_conj]
  · rw [comap_grading, conj_grading, conj_grading, comap_grading]

end Comap

/-- On a finite-dimensional Hilbert space, every unital $`*`-representation, self-adjoint operator
{lean}`D`, and grading {lean}`γ` commuting with the representation and anticommuting with {lean}`D`
form an even spectral triple. -/
def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
    (hγπ : ∀ a, Commute γ (π a)) (hγD : γ * D = -(D * γ)) : EvenSpectralTriple A H where
  toSpectralTriple := SpectralTriple.ofFiniteDimensional π D hD
  grading := γ
  isSelfAdjoint_grading := hγ
  grading_mul_grading := hγγ
  commute_grading_rep := hγπ
  grading_mem_domain _ := Submodule.mem_top
  grading_apply_operator x := by
    rw [SpectralTriple.ofFiniteDimensional_operator_apply,
      SpectralTriple.ofFiniteDimensional_operator_apply]
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T (x : H)) hγD

@[simp]
theorem ofFiniteDimensional_toSpectralTriple [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγD) :
    (ofFiniteDimensional π D hD γ hγ hγγ hγπ hγD).toSpectralTriple =
      SpectralTriple.ofFiniteDimensional π D hD := by rfl

@[simp]
theorem ofFiniteDimensional_grading [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγD) :
    (ofFiniteDimensional π D hD γ hγ hγγ hγπ hγD).grading = γ := by rfl

end EvenSpectralTriple

end TauCeti
