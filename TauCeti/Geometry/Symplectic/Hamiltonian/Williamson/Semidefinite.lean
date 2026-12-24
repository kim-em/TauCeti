/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Semidefinite members of a torus of compact elements of $`sp(V, \omega)`

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space with a compatible complex
structure $`J`, and let $`A : \mathfrak{h} \to sp(V, \omega)` be a linear map from a nonzero
finite-dimensional real space $`\mathfrak{h}` whose values pairwise commute and are $`J`-complex
linear: the infinitesimal action of a torus on $`V` by linear symplectomorphisms. In a common
Darboux basis
({name (full := TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_hamiltonianEndEquiv_symm_eq_sum_apply_smul_elliptic)}`exists_isDarbouxBasis_forall_hamiltonianEndEquiv_symm_eq_sum_apply_smul_elliptic`
in the namespace {name}`TauCeti.SymplecticForm`) every $`A \xi` rotates the plane
$`\operatorname{span}(q_k, p_k)` with angular frequency $`\alpha_k(\xi)`, for linear weights
$`\alpha_k \in \mathfrak{h}^*`, and its quadratic Hamiltonian is
$`v \mapsto \tfrac{1}{2} \omega(A \xi v, v) = \sum_k \alpha_k(\xi) I_k`, which is positive
semidefinite when every $`\alpha_k(\xi)` is nonnegative
({name}`TauCeti.SymplecticForm.apply_apply_nonneg_of_hamiltonianEndEquiv_symm_eq_sum_smul_elliptic`).

This file proves that if the action fixes an isotropic subspace $`W` pointwise and
$`\dim V \le 2 (\dim W + \dim \mathfrak{h})`, then some nonzero $`\xi \in \mathfrak{h}` has a
positive semidefinite quadratic Hamiltonian, $`0 \le \omega(A \xi v, v)` for every $`v`
({forward}`TauCeti.SymplecticForm.exists_ne_zero_forall_apply_apply_nonneg`). If moreover $`A` is
injective, these semidefinite members span $`\mathfrak{h}`
({forward}`TauCeti.SymplecticForm.span_setOf_forall_apply_apply_nonneg`).

* *Few nonzero weights.* A vector $`w` killed by every $`A \xi` has no component in a plane with
  nonzero weight $`\alpha_k`: if $`\alpha_k(\xi) \ne 0`, then $`q_k` and $`p_k` are multiples of
  $`A \xi p_k` and $`A \xi q_k`, so $`\omega(w, q_k) = \omega(w, p_k) = 0` by skew-adjointness.
  Hence $`W` together with the vectors $`q_k` of the planes of nonzero weight spans an isotropic
  subspace in which $`W` is a direct summand, and the number of nonzero weights is at most
  $`n - \dim W \le \dim \mathfrak{h}`, where $`\dim V = 2n`.
* *The nonzero weights form a basis of $`\mathfrak{h}^*`.* If $`A` is not injective, a nonzero
  $`\xi` with $`A \xi = 0` will do. Otherwise, if $`\alpha_k(\xi) = 0` for every $`k`, then
  $`A \xi = 0`, so $`\xi = 0`. Thus $`\xi \mapsto (\alpha_k(\xi))_k`, over the nonzero weights, is
  injective; as there are at most $`\dim \mathfrak{h}` of them it is bijective. The preimages of the
  standard basis vectors therefore form a basis of $`\mathfrak{h}` whose members have all weights
  $`0` or $`1`, so their quadratic Hamiltonians are sums of elliptic blocks $`I_k` and are positive
  semidefinite. As $`\mathfrak{h} \ne 0`, one of them is nonzero.

This is the linear algebra behind the fact that on a symplectic toric manifold a point with a
nontrivial isotropy algebra is a local extremum of some component of the moment map: the isotropy
algebra acts on the tangent space fixing the isotropic orbit tangent space, whose dimension is
$`\dim G - \dim \mathfrak{g}_x = \tfrac{1}{2} \dim M - \dim \mathfrak{g}_x`.

## References

* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513, Section 2.
* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_, Bull. Soc.
  Math. France 116 (1988), 315–339.
-/

public section

open Module

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V}

section Weights

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥] {A : 𝔥 →ₗ[ℝ] Module.End ℝ V}
  {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ V} {α : Fin n → Module.Dual ℝ 𝔥}

omit [FiniteDimensional ℝ V] in
/-- A vector killed by every $`A \xi` has no component in a plane of nonzero weight: if
$`\alpha_k(\xi) \ne 0`, then $`q_k` and $`p_k` are multiples of $`A \xi p_k` and $`A \xi q_k`, and
$`\omega(A \xi u, w) = 0`. -/
private theorem repr_eq_zero_of_forall_apply_eq_zero (hb : ω.IsDarbouxBasis b)
    (hα : ∀ ξ k, A ξ (b (k, 0)) = -α k ξ • b (k, 1) ∧ A ξ (b (k, 1)) = α k ξ • b (k, 0))
    (hskew : ∀ ξ, A ξ ∈ skewAdjointLieSubalgebra ω.toBilinForm) {k : Fin n} (hk : α k ≠ 0)
    {w : V} (hw : ∀ ξ, A ξ w = 0) (a : Fin 2) : b.repr w (k, a) = 0 := by
  obtain ⟨ξ, hξ⟩ := DFunLike.ne_iff.1 hk
  rw [LinearMap.zero_apply] at hξ
  have hsk (u : V) : ω (A ξ u) w = 0 := by
    have h := skewAdjointLieSubalgebra.apply_left
      (⟨A ξ, hskew ξ⟩ : skewAdjointLieSubalgebra ω.toBilinForm) u w
    simpa [hw ξ] using h
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · simpa [(hα ξ k).1, hb.apply_snd, hξ] using hsk (b (k, 0))
  · simpa [(hα ξ k).2, hb.apply_fst, hξ] using hsk (b (k, 1))

/-- *Few nonzero weights.* If {lean}`A` vanishes on an isotropic subspace {lean}`W`, then the number
of planes of nonzero weight is at most $`n - \dim W`: {lean}`W` and the vectors $`q_k` of those
planes span an isotropic subspace in which {lean}`W` is a direct summand. -/
private theorem nat_card_add_finrank_le (hb : ω.IsDarbouxBasis b)
    (hα : ∀ ξ k, A ξ (b (k, 0)) = -α k ξ • b (k, 1) ∧ A ξ (b (k, 1)) = α k ξ • b (k, 0))
    (hskew : ∀ ξ, A ξ ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    {W : Submodule ℝ V} (hW : ω.IsIsotropic W) (hAW : ∀ ξ, ∀ w ∈ W, A ξ w = 0) :
    Nat.card {k // α k ≠ 0} + finrank ℝ W ≤ n := by
  classical
  have hrepr {k : Fin n} (hk : α k ≠ 0) {w : V} (hw : w ∈ W) (a : Fin 2) : b.repr w (k, a) = 0 :=
    repr_eq_zero_of_forall_apply_eq_zero hb hα hskew hk (fun ξ ↦ hAW ξ w hw) a
  -- The span `P` of the vectors `qₖ` of the planes of nonzero weight.
  let T : Set (Fin n × Fin 2) := {p | α p.1 ≠ 0 ∧ p.2 = 0}
  set P : Submodule ℝ V := Submodule.span ℝ (b '' T) with hP
  have hPrange : b '' T = Set.range fun k : {k // α k ≠ 0} ↦ b (k.val, 0) := by
    ext v
    constructor
    · rintro ⟨⟨k, a⟩, ⟨hk, ha⟩, rfl⟩
      exact ⟨⟨k, hk⟩, by simp only at ha; rw [ha]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val, 0), ⟨k.property, rfl⟩, rfl⟩
  have hfinP : finrank ℝ P = Nat.card {k // α k ≠ 0} := by
    rw [hP, hPrange, Nat.card_eq_fintype_card]
    exact finrank_span_eq_card (b.linearIndependent.comp _ fun k l h ↦
      Subtype.ext (congrArg Prod.fst h))
  have hWP : W ⊓ P = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v ⟨hvW, hvP⟩ ↦ b.ext_elem fun p ↦ ?_
    rw [map_zero, zero_apply]
    by_cases hp : p ∈ T
    · exact hrepr hp.1 hvW p.2
    · exact Finsupp.notMem_support_iff.1 fun h ↦ hp (b.mem_span_image.1 hvP h)
  -- `W ⊔ P` is isotropic.
  have hPW : P ≤ ω.orthogonal W := Submodule.span_le.2 fun _ ⟨⟨k, a⟩, ⟨hk, ha⟩, hv⟩ ↦ by
    simp only at ha
    subst ha hv
    refine mem_orthogonal_iff.2 fun w hw ↦ ?_
    rw [← ω.neg_eq, hb.apply_fst, hrepr hk hw, neg_zero]
  have hPiso : ω.IsIsotropic P := isIsotropic_span_iff.2 fun _ ⟨⟨k, _⟩, ⟨_, hk⟩, hv⟩ _
      ⟨⟨l, _⟩, ⟨_, hl⟩, hv'⟩ ↦ by
    simp only at hk hl
    subst hk hl hv hv'
    exact hb.apply_fst_fst k l
  have hWPiso : ω.IsIsotropic (W ⊔ P) := by
    refine isIsotropic_iff.2 fun v hv v' hv' ↦ ?_
    obtain ⟨w, hw, p, hp, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨w', hw', p', hp', rfl⟩ := Submodule.mem_sup.1 hv'
    have h₁ := isIsotropic_iff.1 hW w hw w' hw'
    have h₂ := isIsotropic_iff.1 hPiso p hp p' hp'
    have h₃ := mem_orthogonal_iff.1 (hPW hp') w hw
    have h₄ := mem_orthogonal_iff.1 (hPW hp) w' hw'
    rw [← ω.neg_eq] at h₄
    simp only [map_add, LinearMap.add_apply, h₁, h₂, h₃, neg_eq_zero.1 h₄, add_zero]
  have h₁ := hWPiso.two_mul_finrank_le
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq W P
  rw [hWP, finrank_bot, hfinP] at h₂
  have h₃ : finrank ℝ V = n * 2 := by
    rw [finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

end Weights

/-- *The semidefinite members of a faithful torus of compact elements of $`sp(V, \omega)` fixing a
large isotropic subspace span it.* Let $`A : \mathfrak{h} \to sp(V, \omega)` be an injective linear
map from a finite-dimensional space, with pairwise commuting values that are complex linear for a
complex structure {lean}`J` compatible with {lean}`ω`. If every $`A \xi` vanishes on an isotropic
subspace {lean}`W` with $`\dim V \le 2 (\dim W + \dim \mathfrak{h})`, then the $`\xi` with
$`0 \le \omega(A \xi v, v)` for every $`v` span {lean}`𝔥`. -/
theorem span_setOf_forall_apply_apply_nonneg (hJ : ω.Compatible J)
    {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥] [FiniteDimensional ℝ 𝔥]
    {A : 𝔥 →ₗ[ℝ] Module.End ℝ V} (hA : Function.Injective A)
    (hcomm : ∀ ξ η, Commute (A ξ) (A η))
    (hskew : ∀ ξ, A ξ ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hAJ : ∀ ξ, IsComplexLinearMap J J (A ξ))
    {W : Submodule ℝ V} (hW : ω.IsIsotropic W) (hAW : ∀ ξ, ∀ w ∈ W, A ξ w = 0)
    (hdim : finrank ℝ V ≤ 2 * (finrank ℝ W + finrank ℝ 𝔥)) :
    Submodule.span ℝ {ξ | ∀ v, 0 ≤ ω (A ξ v) v} = ⊤ := by
  classical
  obtain ⟨n, b, α, hb, -, hα, hQ⟩ :=
    exists_isDarbouxBasis_forall_hamiltonianEndEquiv_symm_eq_sum_apply_smul_elliptic hJ A hcomm
      hskew hAJ
  have hcard := nat_card_add_finrank_le hb hα hskew hW hAW
  have h₃ : finrank ℝ V = n * 2 := by
    rw [finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card] at hcard
  -- The nonzero weights separate the points of `𝔥`, and there are at most `dim 𝔥` of them, so
  -- `ξ ↦ (αₖ(ξ))ₖ` is a linear isomorphism onto the functions on the nonzero weights.
  let Φ : 𝔥 →ₗ[ℝ] {k // α k ≠ 0} → ℝ := LinearMap.pi fun k ↦ α k.val
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun ξ hξ ↦ hA ?_
    have hαξ (k : Fin n) : α k ξ = 0 := by
      by_cases hk : α k = 0
      · rw [hk, LinearMap.zero_apply]
      · exact congrFun hξ ⟨k, hk⟩
    have h0 : ω.hamiltonianEndEquiv.symm ⟨A ξ, hskew ξ⟩ = 0 := by simp [hQ, hαξ]
    simpa using congrArg Subtype.val (ω.hamiltonianEndEquiv.symm.map_eq_zero_iff.1 h0)
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_fintype_fun_eq_card] at hle
  let e : 𝔥 ≃ₗ[ℝ] ({k // α k ≠ 0} → ℝ) := LinearEquiv.ofBijective Φ
    ⟨hΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card]; omega)).1 hΦ⟩
  -- The preimages of the standard basis vectors form a basis of `𝔥`, and their weights are `0`
  -- or `1`, so their quadratic Hamiltonians are positive semidefinite.
  rw [eq_top_iff, ← ((Pi.basisFun ℝ _).map e.symm).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  refine Submodule.subset_span fun v ↦ ?_
  refine apply_apply_nonneg_of_hamiltonianEndEquiv_symm_eq_sum_smul_elliptic (hQ _) (fun l ↦ ?_) v
  by_cases hl : α l = 0
  · rw [hl, LinearMap.zero_apply]
  · have h : α l (e.symm (Pi.basisFun ℝ _ k)) = Pi.basisFun ℝ _ k ⟨l, hl⟩ :=
      congrFun (e.apply_symm_apply (Pi.basisFun ℝ _ k)) ⟨l, hl⟩
    rw [Module.Basis.map_apply, h, Pi.basisFun_apply]
    rw [Pi.single_apply]
    split_ifs <;> norm_num

/-- *A torus of compact elements of $`sp(V, \omega)` fixing a large isotropic subspace has a
semidefinite member.* Let $`A : \mathfrak{h} \to sp(V, \omega)` be a linear map from a nonzero
finite-dimensional space, with pairwise commuting values that are complex linear for a complex
structure {lean}`J` compatible with {lean}`ω`. If every $`A \xi` vanishes on an isotropic subspace
{lean}`W` with $`\dim V \le 2 (\dim W + \dim \mathfrak{h})`, then there is $`\xi \ne 0` with
$`0 \le \omega(A \xi v, v)` for every $`v`. -/
theorem exists_ne_zero_forall_apply_apply_nonneg (hJ : ω.Compatible J)
    {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥] [FiniteDimensional ℝ 𝔥] [Nontrivial 𝔥]
    (A : 𝔥 →ₗ[ℝ] Module.End ℝ V) (hcomm : ∀ ξ η, Commute (A ξ) (A η))
    (hskew : ∀ ξ, A ξ ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hAJ : ∀ ξ, IsComplexLinearMap J J (A ξ))
    {W : Submodule ℝ V} (hW : ω.IsIsotropic W) (hAW : ∀ ξ, ∀ w ∈ W, A ξ w = 0)
    (hdim : finrank ℝ V ≤ 2 * (finrank ℝ W + finrank ℝ 𝔥)) :
    ∃ ξ, ξ ≠ 0 ∧ ∀ v, 0 ≤ ω (A ξ v) v := by
  -- A nonzero element of the kernel of `A` will do.
  by_cases hA : Function.Injective A
  swap
  · rw [injective_iff_map_eq_zero] at hA
    push Not at hA
    obtain ⟨ξ, hAξ, hξ0⟩ := hA
    exact ⟨ξ, hξ0, fun v ↦ by simp [hAξ]⟩
  -- Otherwise the semidefinite members span the nonzero space `𝔥`, so one of them is nonzero.
  have hspan := span_setOf_forall_apply_apply_nonneg hJ hA hcomm hskew hAJ hW hAW hdim
  have : ∃ ξ ∈ {ξ | ∀ v, 0 ≤ ω (A ξ v) v}, ξ ≠ 0 := by
    by_contra! h0
    exact top_ne_bot (hspan.symm.trans (Submodule.span_eq_bot.2 h0))
  obtain ⟨ξ, hξ, hξ0⟩ := this
  exact ⟨ξ, hξ0, hξ⟩

end TauCeti.SymplecticForm
