/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms of spectral triples

An _isomorphism_ of spectral triples $`(A_1, H_1, D_1) \to (A_2, H_2, D_2)` is a pair consisting of
a unital $`*`-algebra isomorphism $`\varphi`, a {name}`StarAlgEquiv` over $`\mathbb{C}` from $`A_1`
to $`A_2` and a unitary $`U`, a {name}`LinearIsometryEquiv` over $`\mathbb{C}` from $`H_1` to $`H_2`
such that $`U \pi_1(a) U^* = \pi_2(\varphi a)` for every $`a` and $`U D_1 U^* = D_2` as partial
operators; the last equation includes the equality of domains
$`U(\operatorname{Dom} D_1) = \operatorname{Dom} D_2`. For even triples the unitary must also carry
the grading, $`U \gamma_1 U^* = \gamma_2`.

A $`*`-algebra isomorphism alone is never asked to intertwine the Dirac operators: the unitary, and
with it the equality of transported domains, is part of the data. Equivalently, an isomorphism is a
pair $`(\varphi, U)` for which transporting $`S_1` along $`U` gives the pullback of $`S_2` along
$`\varphi`
({forward (full := TauCeti.SpectralTriple.Iso.conj_eq_comap)}`SpectralTriple.Iso.conj_eq_comap`,
{forward (full := TauCeti.SpectralTriple.Iso.ofConjEqComap)}`SpectralTriple.Iso.ofConjEqComap`);
this packages the transport operations
{name (full := TauCeti.SpectralTriple.conj)}`SpectralTriple.conj` and
{name (full := TauCeti.SpectralTriple.comap)}`SpectralTriple.comap` as isomorphisms.

Isomorphisms form a groupoid: they have identities, inverses and composites satisfying the
groupoid laws, and two isomorphisms with the same algebra map and the same unitary are equal; the
automorphisms of a triple form a group. An isomorphism intertwines the bounded commutators
$`[D, \pi(a)]`, the domains and the actions of the Dirac operators, and preserves their spectra.

## Main definitions & results

* {forward}`TauCeti.SpectralTriple.Iso`: isomorphisms of spectral triples, with {name}`refl`,
  {name}`symm`, {tactic}`trans` and the groupoid laws; a {name}`Group` instance on
  {forward}`TauCeti.SpectralTriple.Iso` $`(S, S)` for the automorphisms.
* {forward (full := TauCeti.SpectralTriple.Iso.conj_eq_comap)}`SpectralTriple.Iso.conj_eq_comap`,
  {forward (full := TauCeti.SpectralTriple.Iso.ofConjEqComap)}`SpectralTriple.Iso.ofConjEqComap`:
  isomorphisms as coincidences of unitary transport and algebra pullback;
  {forward (full := TauCeti.SpectralTriple.Iso.conjIso)}`SpectralTriple.Iso.conjIso` and
  {forward (full := TauCeti.SpectralTriple.Iso.comapIso)}`SpectralTriple.Iso.comapIso` are the
  isomorphisms given by transport and by pullback.
* {forward (full := TauCeti.SpectralTriple.Iso.conjStarAlgEquiv_commutator)}`SpectralTriple.Iso.conjStarAlgEquiv_commutator`:
  $`U [D_1, \pi_1(a)] U^* = [D_2, \pi_2(\varphi a)]`.
* {forward (full := TauCeti.SpectralTriple.Iso.mem_domain_iff)}`SpectralTriple.Iso.mem_domain_iff`,
  {forward (full := TauCeti.SpectralTriple.Iso.operator_apply_unitary)}`SpectralTriple.Iso.operator_apply_unitary`:
  transport of domains and of the action of $`D`.
* {forward (full := TauCeti.SpectralTriple.Iso.spectrum_operator)}`SpectralTriple.Iso.spectrum_operator`:
  isomorphic triples have the same Dirac spectrum.
* {forward (full := TauCeti.SpectralTriple.Iso.ofFiniteDimensional)}`SpectralTriple.Iso.ofFiniteDimensional`:
  isomorphisms of finite-dimensional triples from intertwining of bounded operators.
* {forward}`TauCeti.EvenSpectralTriple.Iso`: the even version, carrying the grading, with the same
  characterisation
  ({forward (full := TauCeti.EvenSpectralTriple.Iso.conj_eq_comap)}`EvenSpectralTriple.Iso.conj_eq_comap`,
  {forward (full := TauCeti.EvenSpectralTriple.Iso.ofConjEqComap)}`EvenSpectralTriple.Iso.ofConjEqComap`).

## References

* A. Connes, _On the spectral characterization of manifolds_, J. Noncommut. Geom. 7 (2013),
  §2 and Appendix 1.
* J. M. Gracia-Bondía, J. C. Várilly, H. Figueroa, _Elements of Noncommutative Geometry_,
  Birkhäuser (2001), Chapter 10.
-/

public section

noncomputable section

namespace TauCeti

variable {A₁ A₂ A₃ A₄ : Type*} [Semiring A₁] [Algebra ℂ A₁] [Star A₁] [Semiring A₂] [Algebra ℂ A₂]
  [Star A₂] [Semiring A₃] [Algebra ℂ A₃] [Star A₃] [Semiring A₄] [Algebra ℂ A₄] [Star A₄]
variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] [CompleteSpace H₄]

namespace SpectralTriple

/-- An *isomorphism of spectral triples* $`S_1 \to S_2`: a unital $`*`-algebra isomorphism
$`\varphi`, a {name}`StarAlgEquiv` over $`\mathbb{C}` from $`A_1` to $`A_2` and a unitary $`U`, a
{name}`LinearIsometryEquiv` over $`\mathbb{C}` from $`H_1` to $`H_2` with
$`U \pi_1(a) U^* = \pi_2(\varphi a)` for every $`a` and $`U D_1 U^* = D_2` as partial operators, so
in particular $`U(\operatorname{Dom} D_1) = \operatorname{Dom} D_2`. -/
@[ext]
structure Iso (S₁ : SpectralTriple A₁ H₁) (S₂ : SpectralTriple A₂ H₂) where
  /-- The $`*`-algebra isomorphism $`\varphi` of an isomorphism of spectral triples. -/
  starAlgEquiv : A₁ ≃⋆ₐ[ℂ] A₂
  /-- The unitary $`U` of an isomorphism of spectral triples. -/
  unitary : H₁ ≃ₗᵢ[ℂ] H₂
  /-- The unitary intertwines the representations: $`U \pi_1(a) U^* = \pi_2(\varphi a)`. -/
  conjStarAlgEquiv_rep (a : A₁) : unitary.conjStarAlgEquiv (S₁.rep a) = S₂.rep (starAlgEquiv a)
  /-- The unitary intertwines the Dirac operators, domains included: $`U D_1 U^* = D_2`. -/
  conj_operator : S₁.operator.conj ((unitary : H₁ ≃L[ℂ] H₂) : H₁ ≃ₗ[ℂ] H₂) = S₂.operator

namespace Iso

attribute [simp] conjStarAlgEquiv_rep

variable {S₁ : SpectralTriple A₁ H₁} {S₂ : SpectralTriple A₂ H₂} {S₃ : SpectralTriple A₃ H₃}
  {S₄ : SpectralTriple A₄ H₄}

/-! ### Isomorphisms as coincidences of transport and pullback -/

/-- An isomorphism $`(\varphi, U) : S_1 \to S_2` says exactly that transporting {lean}`S₁` along
$`U` gives the pullback of {lean}`S₂` along $`\varphi`. -/
theorem conj_eq_comap (e : S₁.Iso S₂) :
    S₁.conj e.unitary = S₂.comap e.starAlgEquiv.toStarAlgHom := by
  ext1
  · ext1 a
    simp
  · simpa using e.conj_operator

/-- The isomorphism of spectral triples given by a $`*`-algebra isomorphism {lean}`φ` and a unitary
{lean}`U` for which transporting {lean}`S₁` along {lean}`U` gives the pullback of {lean}`S₂` along
{lean}`φ`. -/
def ofConjEqComap (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (h : S₁.conj U = S₂.comap φ.toStarAlgHom) : S₁.Iso S₂ where
  starAlgEquiv := φ
  unitary := U
  conjStarAlgEquiv_rep a := by
    simpa using DFunLike.congr_fun (congrArg SpectralTriple.rep h) a
  conj_operator := by simpa using congrArg SpectralTriple.operator h

@[simp]
theorem ofConjEqComap_starAlgEquiv (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (h : S₁.conj U = S₂.comap φ.toStarAlgHom) : (ofConjEqComap φ U h).starAlgEquiv = φ := by rfl

@[simp]
theorem ofConjEqComap_unitary (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (h : S₁.conj U = S₂.comap φ.toStarAlgHom) : (ofConjEqComap φ U h).unitary = U := by rfl

/-- Two spectral triples are isomorphic exactly when some unitary transport of the first is the
pullback of the second along some $`*`-algebra isomorphism. -/
theorem nonempty_iff_exists_conj_eq_comap :
    Nonempty (S₁.Iso S₂) ↔
      ∃ (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂), S₁.conj U = S₂.comap φ.toStarAlgHom :=
  ⟨fun ⟨e⟩ ↦ ⟨e.starAlgEquiv, e.unitary, e.conj_eq_comap⟩,
    fun ⟨φ, U, h⟩ ↦ ⟨ofConjEqComap φ U h⟩⟩

/-! ### Transport of the representation, the domain and the Dirac operator -/

/-- Pointwise form of {name}`conjStarAlgEquiv_rep`: $`U (\pi_1(a) x) = \pi_2(\varphi a) (U x)`. -/
theorem unitary_rep_apply (e : S₁.Iso S₂) (a : A₁) (x : H₁) :
    e.unitary (S₁.rep a x) = S₂.rep (e.starAlgEquiv a) (e.unitary x) := by
  rw [← e.conjStarAlgEquiv_rep, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- The unitary of an isomorphism maps the domain of $`D_1` onto the domain of $`D_2`. -/
@[simp]
theorem mem_domain_iff (e : S₁.Iso S₂) {x : H₁} :
    e.unitary x ∈ S₂.operator.domain ↔ x ∈ S₁.operator.domain := by
  rw [← e.conj_operator, LinearPMap.mem_conj_domain_iff]
  simp

/-- The unitary of an isomorphism intertwines the Dirac operators: $`D_2(U(x)) = U(D_1(x))` for
{lean}`x` in the domain of $`D_1`. -/
theorem operator_apply_unitary (e : S₁.Iso S₂) (x : S₁.operator.domain) :
    S₂.operator ⟨e.unitary x, e.mem_domain_iff.2 x.property⟩ = e.unitary (S₁.operator x) := by
  -- Generalize `D₂` to rewrite it as the conjugate `U D₁ U*` of `D₁`.
  suffices h : ∀ (D : H₂ →ₗ.[ℂ] H₂),
      S₁.operator.conj ((e.unitary : H₁ ≃L[ℂ] H₂) : H₁ ≃ₗ[ℂ] H₂) = D →
      ∀ hx : e.unitary x ∈ D.domain, D ⟨e.unitary x, hx⟩ = e.unitary (S₁.operator x) from
    h _ e.conj_operator _
  rintro _ rfl hx
  exact LinearPMap.conj_apply_map x

/-- An isomorphism intertwines the bounded commutators:
$`U [D_1, \pi_1(a)] U^* = [D_2, \pi_2(\varphi a)]`. -/
@[simp]
theorem conjStarAlgEquiv_commutator (e : S₁.Iso S₂) (a : A₁) :
    e.unitary.conjStarAlgEquiv (S₁.commutator a) = S₂.commutator (e.starAlgEquiv a) := by
  rw [← conj_commutator, e.conj_eq_comap, comap_commutator, StarAlgEquiv.toStarAlgHom_apply]

/-- Pointwise form of {name}`conjStarAlgEquiv_commutator`:
$`U ([D_1, \pi_1(a)] x) = [D_2, \pi_2(\varphi a)] (U x)`. -/
theorem unitary_commutator_apply (e : S₁.Iso S₂) (a : A₁) (x : H₁) :
    e.unitary (S₁.commutator a x) = S₂.commutator (e.starAlgEquiv a) (e.unitary x) := by
  rw [← e.conjStarAlgEquiv_commutator, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- An isomorphism preserves the norms of the bounded commutators. -/
@[simp]
theorem norm_commutator_starAlgEquiv (e : S₁.Iso S₂) (a : A₁) :
    ‖S₂.commutator (e.starAlgEquiv a)‖ = ‖S₁.commutator a‖ := by
  rw [← e.conjStarAlgEquiv_commutator, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp e.unitary _).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e.unitary.symm)

/-- Isomorphic spectral triples have the same Dirac spectrum. -/
theorem spectrum_operator (e : S₁.Iso S₂) : S₂.operator.spectrum = S₁.operator.spectrum := by
  rw [← e.conj_operator, LinearPMap.spectrum_conj]

/-! ### The groupoid of isomorphisms -/

variable (S₁) in
/-- The identity isomorphism of a spectral triple. -/
def refl : S₁.Iso S₁ where
  starAlgEquiv := StarAlgEquiv.refl ℂ A₁
  unitary := LinearIsometryEquiv.refl ℂ H₁
  conjStarAlgEquiv_rep a := by simp
  conj_operator := by
    simpa only [SpectralTriple.conj_operator] using congrArg SpectralTriple.operator S₁.conj_refl

@[simp]
theorem refl_starAlgEquiv : (refl S₁).starAlgEquiv = StarAlgEquiv.refl ℂ A₁ := by rfl

@[simp]
theorem refl_unitary : (refl S₁).unitary = LinearIsometryEquiv.refl ℂ H₁ := by rfl

/-- The inverse of an isomorphism of spectral triples. -/
def symm (e : S₁.Iso S₂) : S₂.Iso S₁ where
  starAlgEquiv := e.starAlgEquiv.symm
  unitary := e.unitary.symm
  conjStarAlgEquiv_rep b := by
    rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_eq,
      e.conjStarAlgEquiv_rep, StarAlgEquiv.apply_symm_apply]
  conj_operator := by
    rw [← e.conj_operator]
    simpa only [SpectralTriple.conj_operator] using
      congrArg SpectralTriple.operator (S₁.conj_conj_symm e.unitary)

@[simp]
theorem symm_starAlgEquiv (e : S₁.Iso S₂) : e.symm.starAlgEquiv = e.starAlgEquiv.symm := by rfl

@[simp]
theorem symm_unitary (e : S₁.Iso S₂) : e.symm.unitary = e.unitary.symm := by rfl

/-- The composite of two isomorphisms of spectral triples. -/
def trans (e : S₁.Iso S₂) (f : S₂.Iso S₃) : S₁.Iso S₃ where
  starAlgEquiv := e.starAlgEquiv.trans f.starAlgEquiv
  unitary := e.unitary.trans f.unitary
  conjStarAlgEquiv_rep a := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply,
      StarAlgEquiv.trans_apply, e.conjStarAlgEquiv_rep, f.conjStarAlgEquiv_rep]
  conj_operator := by
    rw [← f.conj_operator, ← e.conj_operator]
    simpa only [SpectralTriple.conj_operator] using
      (congrArg SpectralTriple.operator (S₁.conj_trans e.unitary f.unitary)).symm

@[simp]
theorem trans_starAlgEquiv (e : S₁.Iso S₂) (f : S₂.Iso S₃) :
    (e.trans f).starAlgEquiv = e.starAlgEquiv.trans f.starAlgEquiv := by rfl

@[simp]
theorem trans_unitary (e : S₁.Iso S₂) (f : S₂.Iso S₃) :
    (e.trans f).unitary = e.unitary.trans f.unitary := by rfl

@[simp]
theorem symm_symm (e : S₁.Iso S₂) : e.symm.symm = e := by
  ext <;> simp

@[simp]
theorem symm_refl : (refl S₁).symm = refl S₁ := by
  ext <;> rfl

@[simp]
theorem refl_trans (e : S₁.Iso S₂) : (refl S₁).trans e = e := by
  ext <;> simp

@[simp]
theorem trans_refl (e : S₁.Iso S₂) : e.trans (refl S₂) = e := by
  ext <;> simp

theorem trans_assoc (e : S₁.Iso S₂) (f : S₂.Iso S₃) (g : S₃.Iso S₄) :
    (e.trans f).trans g = e.trans (f.trans g) := by
  ext <;> simp

@[simp]
theorem self_trans_symm (e : S₁.Iso S₂) : e.trans e.symm = refl S₁ := by
  ext <;> simp

@[simp]
theorem symm_trans_self (e : S₁.Iso S₂) : e.symm.trans e = refl S₂ := by
  ext <;> simp

theorem symm_trans (e : S₁.Iso S₂) (f : S₂.Iso S₃) : (e.trans f).symm = f.symm.trans e.symm := by
  ext <;> simp

/-! ### Transport and pullback as isomorphisms -/

/-- Transporting a spectral triple along a unitary {lean}`U` gives an isomorphic triple, with
$`*`-algebra isomorphism the identity and unitary {lean}`U`. -/
def conjIso (S : SpectralTriple A₁ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) : S.Iso (S.conj U) where
  starAlgEquiv := StarAlgEquiv.refl ℂ A₁
  unitary := U
  conjStarAlgEquiv_rep a := by simp
  conj_operator := (S.conj_operator U).symm

@[simp]
theorem conjIso_starAlgEquiv (S : SpectralTriple A₁ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (conjIso S U).starAlgEquiv = StarAlgEquiv.refl ℂ A₁ := by rfl

@[simp]
theorem conjIso_unitary (S : SpectralTriple A₁ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (conjIso S U).unitary = U := by rfl

/-- Pulling a spectral triple back along a $`*`-algebra isomorphism {lean}`φ` gives an isomorphic
triple, with $`*`-algebra isomorphism {lean}`φ` and unitary the identity. -/
def comapIso (S : SpectralTriple A₂ H₁) (φ : A₁ ≃⋆ₐ[ℂ] A₂) : (S.comap φ.toStarAlgHom).Iso S where
  starAlgEquiv := φ
  unitary := LinearIsometryEquiv.refl ℂ H₁
  conjStarAlgEquiv_rep a := by simp
  conj_operator := by
    simpa only [SpectralTriple.conj_operator, comap_operator] using
      congrArg SpectralTriple.operator (S.comap φ.toStarAlgHom).conj_refl

@[simp]
theorem comapIso_starAlgEquiv (S : SpectralTriple A₂ H₁) (φ : A₁ ≃⋆ₐ[ℂ] A₂) :
    (comapIso S φ).starAlgEquiv = φ := by rfl

@[simp]
theorem comapIso_unitary (S : SpectralTriple A₂ H₁) (φ : A₁ ≃⋆ₐ[ℂ] A₂) :
    (comapIso S φ).unitary = LinearIsometryEquiv.refl ℂ H₁ := by rfl

/-! ### The automorphism group -/

/-- The automorphisms of a spectral triple form a group, with multiplication
{lean}`∀ e f : S.Iso S, e * f = f.trans e` (first $`f`, then $`e`), as for
{name}`LinearIsometryEquiv`. -/
instance (S : SpectralTriple A₁ H₁) : Group (S.Iso S) where
  mul e f := f.trans e
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one := refl S
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := self_trans_symm

theorem one_def (S : SpectralTriple A₁ H₁) : (1 : S.Iso S) = refl S := by rfl

theorem mul_def {S : SpectralTriple A₁ H₁} (e f : S.Iso S) : e * f = f.trans e := by rfl

theorem inv_def {S : SpectralTriple A₁ H₁} (e : S.Iso S) : e⁻¹ = e.symm := by rfl

@[simp]
theorem one_starAlgEquiv (S : SpectralTriple A₁ H₁) : (1 : S.Iso S).starAlgEquiv = 1 := by rfl

@[simp]
theorem one_unitary (S : SpectralTriple A₁ H₁) : (1 : S.Iso S).unitary = 1 := by rfl

@[simp]
theorem mul_starAlgEquiv {S : SpectralTriple A₁ H₁} (e f : S.Iso S) :
    (e * f).starAlgEquiv = e.starAlgEquiv * f.starAlgEquiv := by rfl

@[simp]
theorem mul_unitary {S : SpectralTriple A₁ H₁} (e f : S.Iso S) :
    (e * f).unitary = e.unitary * f.unitary := by rfl

@[simp]
theorem inv_starAlgEquiv {S : SpectralTriple A₁ H₁} (e : S.Iso S) :
    e⁻¹.starAlgEquiv = e.starAlgEquiv⁻¹ := by rfl

@[simp]
theorem inv_unitary {S : SpectralTriple A₁ H₁} (e : S.Iso S) : e⁻¹.unitary = e.unitary⁻¹ := by rfl

/-! ### Finite-dimensional spectral triples -/

/-- Two finite-dimensional spectral triples $`(\pi_1, D_1)` and $`(\pi_2, D_2)` are isomorphic
through $`(\varphi, U)` as soon as $`U \pi_1(a) U^* = \pi_2(\varphi a)` for every $`a` and
$`U D_1 U^* = D_2`. -/
def ofFiniteDimensional [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {π₁ : A₁ →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A₂ →⋆ₐ[ℂ] H₂ →L[ℂ] H₂} {D₁ : H₁ →L[ℂ] H₁}
    {D₂ : H₂ →L[ℂ] H₂} (hD₁ : IsSelfAdjoint D₁) (hD₂ : IsSelfAdjoint D₂) (φ : A₁ ≃⋆ₐ[ℂ] A₂)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hπ : ∀ a, U.conjStarAlgEquiv (π₁ a) = π₂ (φ a))
    (hD : U.conjStarAlgEquiv D₁ = D₂) :
    (SpectralTriple.ofFiniteDimensional π₁ D₁ hD₁).Iso
      (SpectralTriple.ofFiniteDimensional π₂ D₂ hD₂) where
  starAlgEquiv := φ
  unitary := U
  conjStarAlgEquiv_rep := by simpa using hπ
  conj_operator := by
    rw [ofFiniteDimensional_operator, ofFiniteDimensional_operator, LinearPMap.conj_toPMap,
      Submodule.map_top, LinearEquiv.range, ← hD]
    refine congrArg (LinearMap.toPMap · ⊤) (LinearMap.ext fun x ↦ ?_)
    simp

@[simp]
theorem ofFiniteDimensional_starAlgEquiv [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {π₁ : A₁ →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A₂ →⋆ₐ[ℂ] H₂ →L[ℂ] H₂} {D₁ : H₁ →L[ℂ] H₁}
    {D₂ : H₂ →L[ℂ] H₂} (hD₁ : IsSelfAdjoint D₁) (hD₂ : IsSelfAdjoint D₂) (φ : A₁ ≃⋆ₐ[ℂ] A₂)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hπ : ∀ a, U.conjStarAlgEquiv (π₁ a) = π₂ (φ a))
    (hD : U.conjStarAlgEquiv D₁ = D₂) :
    (ofFiniteDimensional hD₁ hD₂ φ U hπ hD).starAlgEquiv = φ := by rfl

@[simp]
theorem ofFiniteDimensional_unitary [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {π₁ : A₁ →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A₂ →⋆ₐ[ℂ] H₂ →L[ℂ] H₂} {D₁ : H₁ →L[ℂ] H₁}
    {D₂ : H₂ →L[ℂ] H₂} (hD₁ : IsSelfAdjoint D₁) (hD₂ : IsSelfAdjoint D₂) (φ : A₁ ≃⋆ₐ[ℂ] A₂)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hπ : ∀ a, U.conjStarAlgEquiv (π₁ a) = π₂ (φ a))
    (hD : U.conjStarAlgEquiv D₁ = D₂) :
    (ofFiniteDimensional hD₁ hD₂ φ U hπ hD).unitary = U := by rfl

end Iso

end SpectralTriple

/-! ### Isomorphisms of even spectral triples -/

namespace EvenSpectralTriple

/-- An *isomorphism of even spectral triples* $`S_1 \to S_2`: an isomorphism $`(\varphi, U)` of the
underlying spectral triples whose unitary also carries the grading, $`U \gamma_1 U^* = \gamma_2`. -/
@[ext]
structure Iso (S₁ : EvenSpectralTriple A₁ H₁) (S₂ : EvenSpectralTriple A₂ H₂) extends
    S₁.toSpectralTriple.Iso S₂.toSpectralTriple where
  /-- The unitary intertwines the gradings: $`U \gamma_1 U^* = \gamma_2`. -/
  conjStarAlgEquiv_grading : unitary.conjStarAlgEquiv S₁.grading = S₂.grading

namespace Iso

attribute [simp] conjStarAlgEquiv_grading

variable {S₁ : EvenSpectralTriple A₁ H₁} {S₂ : EvenSpectralTriple A₂ H₂}
  {S₃ : EvenSpectralTriple A₃ H₃} {S₄ : EvenSpectralTriple A₄ H₄}

/-- An isomorphism of even spectral triples is determined by the underlying isomorphism of
spectral triples. -/
theorem toIso_injective :
    Function.Injective (toIso : S₁.Iso S₂ → S₁.toSpectralTriple.Iso S₂.toSpectralTriple) := by
  rintro ⟨e, _⟩ ⟨f, _⟩ rfl
  rfl

/-- Transporting {lean}`S₁` along the unitary of an isomorphism of even spectral triples gives the
pullback of {lean}`S₂` along its $`*`-algebra isomorphism; {forward}`ofConjEqComap` is the converse,
so an isomorphism is exactly a pair $`(\varphi, U)` for which transport and pullback agree. -/
theorem conj_eq_comap (e : S₁.Iso S₂) :
    S₁.conj e.unitary = S₂.comap e.starAlgEquiv.toStarAlgHom := by
  ext1
  · rw [conj_toSpectralTriple, comap_toSpectralTriple, e.toIso.conj_eq_comap]
  · rw [conj_toSpectralTriple, comap_toSpectralTriple, e.toIso.conj_eq_comap]
  · rw [conj_grading, comap_grading, e.conjStarAlgEquiv_grading]

/-- The isomorphism of even spectral triples given by a $`*`-algebra isomorphism {lean}`φ` and a
unitary {lean}`U` for which transporting {lean}`S₁` along {lean}`U` gives the pullback of {lean}`S₂`
along {lean}`φ`. -/
def ofConjEqComap (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (h : S₁.conj U = S₂.comap φ.toStarAlgHom) : S₁.Iso S₂ where
  toIso := SpectralTriple.Iso.ofConjEqComap φ U <| by
    rw [← conj_toSpectralTriple, h, comap_toSpectralTriple]
  conjStarAlgEquiv_grading := by simpa using congrArg EvenSpectralTriple.grading h

@[simp]
theorem ofConjEqComap_starAlgEquiv (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (h : S₁.conj U = S₂.comap φ.toStarAlgHom) : (ofConjEqComap φ U h).starAlgEquiv = φ := by rfl

@[simp]
theorem ofConjEqComap_unitary (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (h : S₁.conj U = S₂.comap φ.toStarAlgHom) : (ofConjEqComap φ U h).unitary = U := by rfl

/-- Two even spectral triples are isomorphic exactly when some unitary transport of the first is
the pullback of the second along some $`*`-algebra isomorphism. -/
theorem nonempty_iff_exists_conj_eq_comap :
    Nonempty (S₁.Iso S₂) ↔
      ∃ (φ : A₁ ≃⋆ₐ[ℂ] A₂) (U : H₁ ≃ₗᵢ[ℂ] H₂), S₁.conj U = S₂.comap φ.toStarAlgHom :=
  ⟨fun ⟨e⟩ ↦ ⟨e.starAlgEquiv, e.unitary, e.conj_eq_comap⟩,
    fun ⟨φ, U, h⟩ ↦ ⟨ofConjEqComap φ U h⟩⟩

/-- Pointwise form of {name}`conjStarAlgEquiv_grading`: $`U(\gamma_1(x)) = \gamma_2(U(x))`. -/
theorem unitary_grading_apply (e : S₁.Iso S₂) (x : H₁) :
    e.unitary (S₁.grading x) = S₂.grading (e.unitary x) := by
  rw [← e.conjStarAlgEquiv_grading, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

variable (S₁) in
/-- The identity isomorphism of an even spectral triple. -/
def refl : S₁.Iso S₁ where
  toIso := SpectralTriple.Iso.refl S₁.toSpectralTriple
  conjStarAlgEquiv_grading := by simp

@[simp]
theorem refl_toIso : (refl S₁).toIso = SpectralTriple.Iso.refl S₁.toSpectralTriple := by rfl

/-- The inverse of an isomorphism of even spectral triples. -/
def symm (e : S₁.Iso S₂) : S₂.Iso S₁ where
  toIso := e.toIso.symm
  conjStarAlgEquiv_grading := by
    rw [SpectralTriple.Iso.symm_unitary, ← LinearIsometryEquiv.symm_conjStarAlgEquiv,
      StarAlgEquiv.symm_apply_eq, e.conjStarAlgEquiv_grading]

@[simp]
theorem symm_toIso (e : S₁.Iso S₂) : e.symm.toIso = e.toIso.symm := by rfl

/-- The composite of two isomorphisms of even spectral triples. -/
def trans (e : S₁.Iso S₂) (f : S₂.Iso S₃) : S₁.Iso S₃ where
  toIso := e.toIso.trans f.toIso
  conjStarAlgEquiv_grading := by
    rw [SpectralTriple.Iso.trans_unitary, LinearIsometryEquiv.conjStarAlgEquiv_trans,
      StarAlgEquiv.trans_apply, e.conjStarAlgEquiv_grading, f.conjStarAlgEquiv_grading]

@[simp]
theorem trans_toIso (e : S₁.Iso S₂) (f : S₂.Iso S₃) :
    (e.trans f).toIso = e.toIso.trans f.toIso := by rfl

@[simp]
theorem symm_symm (e : S₁.Iso S₂) : e.symm.symm = e :=
  toIso_injective <| by simp

@[simp]
theorem symm_refl : (refl S₁).symm = refl S₁ :=
  toIso_injective <| by simp

@[simp]
theorem refl_trans (e : S₁.Iso S₂) : (refl S₁).trans e = e :=
  toIso_injective <| by simp

@[simp]
theorem trans_refl (e : S₁.Iso S₂) : e.trans (refl S₂) = e :=
  toIso_injective <| by simp

theorem trans_assoc (e : S₁.Iso S₂) (f : S₂.Iso S₃) (g : S₃.Iso S₄) :
    (e.trans f).trans g = e.trans (f.trans g) :=
  toIso_injective <| by simp [SpectralTriple.Iso.trans_assoc]

@[simp]
theorem self_trans_symm (e : S₁.Iso S₂) : e.trans e.symm = refl S₁ :=
  toIso_injective <| by simp

@[simp]
theorem symm_trans_self (e : S₁.Iso S₂) : e.symm.trans e = refl S₂ :=
  toIso_injective <| by simp

theorem symm_trans (e : S₁.Iso S₂) (f : S₂.Iso S₃) : (e.trans f).symm = f.symm.trans e.symm :=
  toIso_injective <| by simp [SpectralTriple.Iso.symm_trans]

/-- Transporting an even spectral triple along a unitary {lean}`U` gives an isomorphic even triple,
with $`*`-algebra isomorphism the identity and unitary {lean}`U`. -/
def conjIso (S : EvenSpectralTriple A₁ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) : S.Iso (S.conj U) where
  starAlgEquiv := StarAlgEquiv.refl ℂ A₁
  unitary := U
  conjStarAlgEquiv_rep a := by simp
  conj_operator := by simp
  conjStarAlgEquiv_grading := by simp

@[simp]
theorem conjIso_starAlgEquiv (S : EvenSpectralTriple A₁ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (conjIso S U).starAlgEquiv = StarAlgEquiv.refl ℂ A₁ := by rfl

@[simp]
theorem conjIso_unitary (S : EvenSpectralTriple A₁ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (conjIso S U).unitary = U := by rfl

/-- Pulling an even spectral triple back along a $`*`-algebra isomorphism {lean}`φ` gives an
isomorphic even triple, with $`*`-algebra isomorphism {lean}`φ` and unitary the identity. -/
def comapIso (S : EvenSpectralTriple A₂ H₁) (φ : A₁ ≃⋆ₐ[ℂ] A₂) :
    (S.comap φ.toStarAlgHom).Iso S where
  starAlgEquiv := φ
  unitary := LinearIsometryEquiv.refl ℂ H₁
  conjStarAlgEquiv_rep a := by simp
  conj_operator := by
    simpa using (SpectralTriple.Iso.comapIso S.toSpectralTriple φ).conj_operator
  conjStarAlgEquiv_grading := by simp

@[simp]
theorem comapIso_starAlgEquiv (S : EvenSpectralTriple A₂ H₁) (φ : A₁ ≃⋆ₐ[ℂ] A₂) :
    (comapIso S φ).starAlgEquiv = φ := by rfl

@[simp]
theorem comapIso_unitary (S : EvenSpectralTriple A₂ H₁) (φ : A₁ ≃⋆ₐ[ℂ] A₂) :
    (comapIso S φ).unitary = LinearIsometryEquiv.refl ℂ H₁ := by rfl

/-- The automorphisms of an even spectral triple form a group, with multiplication
{lean}`∀ e f : S.Iso S, e * f = f.trans e`. -/
instance (S : EvenSpectralTriple A₁ H₁) : Group (S.Iso S) where
  mul e f := f.trans e
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one := refl S
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := self_trans_symm

theorem one_def (S : EvenSpectralTriple A₁ H₁) : (1 : S.Iso S) = refl S := by rfl

theorem mul_def {S : EvenSpectralTriple A₁ H₁} (e f : S.Iso S) : e * f = f.trans e := by rfl

theorem inv_def {S : EvenSpectralTriple A₁ H₁} (e : S.Iso S) : e⁻¹ = e.symm := by rfl

@[simp]
theorem one_toIso (S : EvenSpectralTriple A₁ H₁) : (1 : S.Iso S).toIso = 1 := by rfl

@[simp]
theorem mul_toIso {S : EvenSpectralTriple A₁ H₁} (e f : S.Iso S) :
    (e * f).toIso = e.toIso * f.toIso := by rfl

@[simp]
theorem inv_toIso {S : EvenSpectralTriple A₁ H₁} (e : S.Iso S) : e⁻¹.toIso = e.toIso⁻¹ := by rfl

end Iso

end EvenSpectralTriple

end TauCeti
