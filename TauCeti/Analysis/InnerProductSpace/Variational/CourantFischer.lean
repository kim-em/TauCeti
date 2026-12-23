/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax
import scripts.DocRoles

set_option doc.verso true

/-!
# Courant–Fischer on the form domain of a compact form pair

Let $`P` be a compact form pair over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`: a compact
injective inclusion $`j : V \to H` of dense range and a bounded Hermitian form $`a` on $`V` whose
energy $`q(u) = \operatorname{re} a(u, u)` satisfies $`c \|u\|^2 \le q(u) + \omega \|j u\|^2` with
$`c > 0`. For a submodule $`L` of $`V` and $`n : \mathbb{N}`, the *min–max value*
({forward}`TauCeti.CompactFormPair.rayleighMinMax`) is

$`\inf_{M \le L,\ \dim M = n + 1} \sup_{u \in M,\ u \ne 0} q(u) / \|j u\|^2`.

When $`L` has no $`(n + 1)`-dimensional subspace the infimum is over the empty set and the value is
the junk value $`0` ({forward}`TauCeti.CompactFormPair.rayleighMinMax_eq_zero`). The Rayleigh
quotient is bounded below by $`-\omega` on the nonzero $`u \in V`, and above on every
finite-dimensional $`M`, because $`j` is bounded below there; so the infimum and the suprema are
genuine.

The main theorem is the *Courant–Fischer min–max principle on the form domain*
({forward}`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax`): if $`j u_0, j u_1, \ldots` is a
Hilbert basis of $`H` formed by variational eigenvectors,
$`a(u_k, v) = \lambda_k \langle j u_k, j v \rangle` for every $`v`, with
$`\lambda_0 \le \lambda_1 \le \cdots`, then $`\lambda_n` equals
{forward}`TauCeti.CompactFormPair.rayleighMinMax` of $`\top` and $`n`. In particular the eigenvalue
sequence does not depend on the choice of the eigenbasis
({forward}`TauCeti.CompactFormPair.eigenvalue_eq_of_hilbertBasis`). The argument applies the
estimates of {name}`TauCeti.re_apply_self_le_mul_norm_sq_of_mem_span`,
{name}`TauCeti.mul_norm_sq_le_re_apply_self_of_forall_inner_eq_zero` and
{name}`TauCeti.exists_mem_apply_ne_zero_mul_norm_sq_le_re_apply_self`, stated for a Hermitian form
$`B` with $`re B v v \ge 0` and a linear map $`J`, to $`J = j` and to
$`B = a + \omega \langle j \cdot, j \cdot \rangle` for a shift $`\omega` that makes this form
nonnegative; the eigenvalues of the shifted form are $`\lambda_k + \omega`:

* on the span of $`u_0, \ldots, u_n` the form is diagonal, so $`q(v) \le \lambda_n \|j v\|^2` there,
  with equality at $`u_n` ({forward}`TauCeti.CompactFormPair.energy_le_mul_norm_sq_of_mem_span`,
  {forward}`TauCeti.CompactFormPair.iSup_rayleigh_span_eq`);
* *Bessel's inequality for the shifted energy*: for every finite set of indices,
  $`\sum_k (\lambda_k + \alpha) |\langle j u_k, j v \rangle|^2 \le q(v) + \alpha \|j v\|^2` whenever
  $`q + \alpha \|j \cdot\|^2 \ge 0`
  ({forward}`TauCeti.CompactFormPair.sum_mul_norm_inner_sq_le_energy_add`); with Parseval's identity
  this gives $`\lambda_n \|j v\|^2 \le q(v)` whenever $`j v` is orthogonal to
  $`j u_0, \ldots, j u_{n-1}`
  ({forward}`TauCeti.CompactFormPair.mul_norm_sq_le_energy_of_forall_inner_eq_zero`). Only the lower
  bound $`\lambda_k \ge \lambda_n` for $`k \ge n` is used;
* every subspace of dimension at least $`n + 1` contains a nonzero $`v` with $`j v` orthogonal to
  the $`n` vectors $`j u_0, \ldots, j u_{n-1}`
  ({forward}`TauCeti.CompactFormPair.exists_mem_ne_zero_mul_norm_sq_le_energy`).

The obstacle count is the first $`n` eigenvectors for an $`(n + 1)`-dimensional subspace. No
divergence $`\lambda_n \to \infty` and no completeness of $`V` are used. For a real nonnegative form
on a vector space the same principle, in its least-bound form, is
{name}`TauCeti.isLeast_minMax_of_hilbertBasis`; here the scalars are $`\mathbb{R}` or $`\mathbb{C}`
and the form is only bounded below after a shift.

## References

* V. Ivrii, _Partial Differential Equations_, Chapter 13, §13.1, Corollary 1. As printed it
  imposes $`n` obstacle conditions on an $`n`-dimensional subspace, which may leave only $`0`; the
  count used here is $`n` conditions on an $`(n + 1)`-dimensional subspace.
* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §1.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : CompactFormPair 𝕜 V H)

/-! ### The min–max value -/

/-- The *min–max value* of a compact form pair on a submodule {lean}`L` of {lean}`V`: the infimum,
over the $`(n + 1)`-dimensional submodules $`M \le L`, of the supremum of the Rayleigh quotient
$`q(u) / \|j u\|^2` over the nonzero $`u \in M`. When {lean}`L` has no $`(n + 1)`-dimensional
submodule it is the junk value $`0`. -/
noncomputable def rayleighMinMax (L : Submodule 𝕜 V) (n : ℕ) : ℝ :=
  ⨅ M : {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1},
    ⨆ u : {u : V // u ∈ M.val ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2

theorem rayleighMinMax_def (L : Submodule 𝕜 V) (n : ℕ) :
    P.rayleighMinMax L n =
      ⨅ M : {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1},
        ⨆ u : {u : V // u ∈ M.val ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2 :=
  (rfl)

/-- The Rayleigh quotient $`q(u) / \|j u\|^2` is bounded below on {lean}`V`. -/
theorem bddBelow_range_rayleigh :
    BddBelow (Set.range fun u : V ↦ P.energy u / ‖P.inclusion u‖ ^ 2) := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  refine ⟨-max ω 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  rcases eq_or_ne (P.inclusion u) 0 with hu | hu
  · simp [hu]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h u, le_max_left ω 0, le_max_right ω 0, sq_nonneg ‖u‖, sq_nonneg ‖P.inclusion u‖]

/-- On a finite-dimensional submodule {lean}`M` of {lean}`V` the Rayleigh quotient
$`q(u) / \|j u\|^2` of the nonzero $`u \in M` is bounded above: $`j` is injective, hence bounded
below on {lean}`M`. -/
theorem bddAbove_range_rayleigh (M : Submodule 𝕜 V) [FiniteDimensional 𝕜 M] :
    BddAbove (Set.range fun u : {u : V // u ∈ M ∧ u ≠ 0} ↦
      P.energy u / ‖P.inclusion u‖ ^ 2) := by
  have hinj : Function.Injective ((P.inclusion : V →ₗ[𝕜] H) ∘ₗ M.subtype) :=
    P.injective.comp Subtype.val_injective
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz _).1 hinj
  refine ⟨‖P.form‖ * K ^ 2, ?_⟩
  rintro _ ⟨⟨u, huM, hu0⟩, rfl⟩
  have hju := P.norm_inclusion_pos hu0
  have hnorm : ‖u‖ ≤ K * ‖P.inclusion u‖ :=
    ZeroHomClass.bound_of_antilipschitz _ hK (⟨u, huM⟩ : M)
  have hq : P.energy u ≤ ‖P.form‖ * ‖u‖ ^ 2 := by
    rw [energy_def, sq, ← mul_assoc]
    exact (re_le_norm _).trans (P.form.le_opNorm₂ u u)
  rw [div_le_iff₀ (by positivity)]
  calc P.energy u ≤ ‖P.form‖ * ‖u‖ ^ 2 := hq
    _ ≤ ‖P.form‖ * (K * ‖P.inclusion u‖) ^ 2 := by gcongr
    _ = ‖P.form‖ * K ^ 2 * ‖P.inclusion u‖ ^ 2 := by ring

variable {P}

/-- The supremum of the Rayleigh quotient over the nonzero vectors of a submodule of positive
finite dimension is at least its value at any such vector. -/
theorem rayleigh_le_iSup {M : Submodule 𝕜 V} [FiniteDimensional 𝕜 M] {u : V}
    (huM : u ∈ M) (hu0 : u ≠ 0) :
    P.energy u / ‖P.inclusion u‖ ^ 2 ≤
      ⨆ w : {w : V // w ∈ M ∧ w ≠ 0}, P.energy w / ‖P.inclusion w‖ ^ 2 :=
  le_ciSup (f := fun w : {w : V // w ∈ M ∧ w ≠ 0} ↦ P.energy w / ‖P.inclusion w‖ ^ 2)
    (P.bddAbove_range_rayleigh M) ⟨u, huM, hu0⟩

/-- The suprema in the definition of {name}`rayleighMinMax` are bounded below uniformly in $`M`. -/
private theorem bddBelow_range_iSup_rayleigh (L : Submodule 𝕜 V) (n : ℕ) :
    BddBelow (Set.range fun M : {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} ↦
      ⨆ u : {u : V // u ∈ M.val ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2) := by
  obtain ⟨C, hC⟩ := P.bddBelow_range_rayleigh
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨M, -, hM⟩, rfl⟩
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, huM, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by omega) : M ≠ ⊥)
  exact (hC ⟨u, rfl⟩).trans (rayleigh_le_iSup huM hu0)

/-- The min–max value of {lean}`L` is at most the supremum of the Rayleigh quotient on any
$`(n + 1)`-dimensional submodule $`M \le L`. -/
theorem rayleighMinMax_le_iSup {L M : Submodule 𝕜 V} {n : ℕ} (hML : M ≤ L)
    (hM : Module.finrank 𝕜 M = n + 1) :
    P.rayleighMinMax L n ≤ ⨆ u : {u : V // u ∈ M ∧ u ≠ 0}, P.energy u / ‖P.inclusion u‖ ^ 2 :=
  ciInf_le (bddBelow_range_iSup_rayleigh L n) ⟨M, hML, hM⟩

/-- *Upper bound by a test space.* If $`M \le L` has dimension $`n + 1` and $`q(v) \le C \|j v\|^2`
on {lean}`M`, then the min–max value of {lean}`L` is at most {lean}`C`. -/
theorem rayleighMinMax_le_of_forall_mem {L M : Submodule 𝕜 V} {n : ℕ} {C : ℝ} (hML : M ≤ L)
    (hM : Module.finrank 𝕜 M = n + 1) (h : ∀ v ∈ M, P.energy v ≤ C * ‖P.inclusion v‖ ^ 2) :
    P.rayleighMinMax L n ≤ C := by
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v₀, hv₀M, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by omega) : M ≠ ⊥)
  have : Nonempty {v : V // v ∈ M ∧ v ≠ 0} := ⟨⟨v₀, hv₀M, hv₀⟩⟩
  refine (rayleighMinMax_le_iSup hML hM).trans (ciSup_le fun ⟨v, hvM, hv0⟩ ↦ ?_)
  have hjv := P.norm_inclusion_pos hv0
  exact (div_le_iff₀ (by positivity)).2 (h v hvM)

/-- A lower bound for the min–max value: if {lean}`L` has an $`(n + 1)`-dimensional submodule, and
every such submodule contains a nonzero $`u` with Rayleigh quotient at least {lean}`C`, then
$`C \le \operatorname{rayleighMinMax}(L, n)`. -/
theorem le_rayleighMinMax {L : Submodule 𝕜 V} {n : ℕ} {C : ℝ}
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1)
    (h : ∀ M ≤ L, Module.finrank 𝕜 M = n + 1 →
      ∃ u ∈ M, u ≠ 0 ∧ C ≤ P.energy u / ‖P.inclusion u‖ ^ 2) :
    C ≤ P.rayleighMinMax L n := by
  obtain ⟨M₀, hM₀L, hM₀⟩ := hL
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨⟨M₀, hM₀L, hM₀⟩⟩
  refine le_ciInf fun ⟨M, hML, hM⟩ ↦ ?_
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, huM, hu0, hCu⟩ := h M hML hM
  exact hCu.trans (rayleigh_le_iSup huM hu0)

/-- *The junk value.* If {lean}`L` has no $`(n + 1)`-dimensional submodule, its min–max value is
$`0`. -/
theorem rayleighMinMax_eq_zero {L : Submodule 𝕜 V} {n : ℕ}
    (h : ∀ M ≤ L, Module.finrank 𝕜 M ≠ n + 1) : P.rayleighMinMax L n = 0 := by
  have : IsEmpty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨fun M ↦ h M.val M.property.1 M.property.2⟩
  exact Real.iInf_of_isEmpty _

/-- *Monotonicity in the subspace.* Enlarging {lean}`L` can only lower the min–max value, as long as
the smaller subspace has an $`(n + 1)`-dimensional submodule. -/
theorem rayleighMinMax_le_rayleighMinMax_of_le {L L' : Submodule 𝕜 V} {n : ℕ} (hLL' : L ≤ L')
    (hL : ∃ M ≤ L, Module.finrank 𝕜 M = n + 1) :
    P.rayleighMinMax L' n ≤ P.rayleighMinMax L n := by
  obtain ⟨M₀, hM₀L, hM₀⟩ := hL
  have : Nonempty {M : Submodule 𝕜 V // M ≤ L ∧ Module.finrank 𝕜 M = n + 1} :=
    ⟨⟨M₀, hM₀L, hM₀⟩⟩
  exact le_ciInf fun ⟨_, hML, hM⟩ ↦ rayleighMinMax_le_iSup (hML.trans hLL') hM

/-! ### Estimates along an orthonormal family of eigenvectors -/

section Eigenvectors

/-- Variational eigenvectors of {lean}`P` are eigenvectors of the shifted form
$`a + \alpha \langle j \cdot, j \cdot \rangle`, with eigenvalues shifted by {lean}`α`. -/
private theorem shiftedForm_apply_of_mem_formEigenspace {ι : Type*} {u : ι → V} {lam : ι → ℝ}
    (α : ℝ) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (k : ι) (v : V) :
    (ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ (u k) v =
      ((lam k + α : ℝ) : 𝕜) *
        ⟪(P.inclusion : V →ₗ[𝕜] H) (u k), (P.inclusion : V →ₗ[𝕜] H) v⟫_𝕜 := by
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.shiftedForm_apply, mem_formEigenspace.1 (heq k), ofReal_add, add_mul]

/-- The diagonal of the shifted form $`a + \alpha \langle j \cdot, j \cdot \rangle` is the shifted
energy. -/
private theorem re_shiftedForm_toLinearMap₁₂_self (α : ℝ) (w : V) :
    re ((ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ w w) =
      P.energy w + α * ‖P.inclusion w‖ ^ 2 := by
  rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.re_shiftedForm_self, energy_def]

/-- The shifted form $`a + \alpha \langle j \cdot, j \cdot \rangle`, viewed as a sesquilinear map,
is Hermitian. -/
private theorem shiftedForm_toLinearMap₁₂_eq_star (α : ℝ) (v w : V) :
    (ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ v w =
      star ((ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂ w v) := by
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  exact ContinuousLinearMap.shiftedForm_eq_star P.inclusion P.hermitian α v w

/-- Some shift $`a + \omega \langle j \cdot, j \cdot \rangle` of the form of {lean}`P` has
nonnegative real part on the diagonal. -/
private theorem exists_re_shiftedForm_nonneg : ∃ ω : ℝ, ∀ w : V,
    0 ≤ re ((ContinuousLinearMap.shiftedForm P.inclusion P.form ω).toLinearMap₁₂ w w) := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  refine ⟨ω, fun w ↦ ?_⟩
  rw [re_shiftedForm_toLinearMap₁₂_self]
  exact (by positivity : 0 ≤ c * ‖w‖ ^ 2).trans (h w)

/-- *Bessel's inequality for the shifted energy.* Let {lean}`u` be variational eigenvectors,
$`a(u_k, v) = \lambda_k \langle j u_k, j v \rangle`, with orthonormal images $`j u_k`, and let
{lean}`α` be a shift for which $`q + \alpha \|j \cdot\|^2` is nonnegative. Then for every finite set
{lean}`s` of indices,
$`\sum_{k \in s} (\lambda_k + \alpha) |\langle j u_k, j v \rangle|^2 \le q(v) + \alpha \|j v\|^2`.
This is {name}`TauCeti.sum_mul_norm_inner_sq_le_re_apply_self` for the shifted form. -/
theorem sum_mul_norm_inner_sq_le_energy_add {ι : Type*} {u : ι → V} {lam : ι → ℝ} {α : ℝ}
    (hα : ∀ w, 0 ≤ P.energy w + α * ‖P.inclusion w‖ ^ 2)
    (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k)) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (v : V) (s : Finset ι) :
    ∑ k ∈ s, (lam k + α) * ‖⟪P.inclusion (u k), P.inclusion v⟫_𝕜‖ ^ 2 ≤
      P.energy v + α * ‖P.inclusion v‖ ^ 2 := by
  have := sum_mul_norm_inner_sq_le_re_apply_self
    (B := (ContinuousLinearMap.shiftedForm P.inclusion P.form α).toLinearMap₁₂)
    (J := (P.inclusion : V →ₗ[𝕜] H)) (shiftedForm_toLinearMap₁₂_eq_star α)
    (fun w ↦ by rw [re_shiftedForm_toLinearMap₁₂_self]; exact hα w)
    (by simpa only [ContinuousLinearMap.coe_coe] using hu)
    (shiftedForm_apply_of_mem_formEigenspace α heq) v s
  simpa only [ContinuousLinearMap.coe_coe, re_shiftedForm_toLinearMap₁₂_self] using this

/-- *The upper half of Courant–Fischer.* Let $`u_0, u_1, \ldots` be variational eigenvectors,
$`a(u_k, v) = \lambda_k \langle j u_k, j v \rangle`, with orthonormal images $`j u_k` and
$`\lambda_i \le \lambda_n` for $`i \le n`. Every {lean}`v` in the span of $`u_0, \ldots, u_n` has
$`q(v) \le \lambda_n \|j v\|^2`. This is {name}`TauCeti.re_apply_self_le_mul_norm_sq_of_mem_span`
for the form of {lean}`P`. -/
theorem energy_le_mul_norm_sq_of_mem_span {u : ℕ → V} {lam : ℕ → ℝ} {n : ℕ}
    (hlam : ∀ i ≤ n, lam i ≤ lam n) (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {v : V}
    (hv : v ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i)) :
    P.energy v ≤ lam n * ‖P.inclusion v‖ ^ 2 := by
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
    energy_def] using re_apply_self_le_mul_norm_sq_of_mem_span (B := P.form.toLinearMap₁₂)
      (J := (P.inclusion : V →ₗ[𝕜] H)) hlam
      (by simpa only [ContinuousLinearMap.coe_coe] using hu)
      (fun k v ↦ by
        simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
          ContinuousLinearMap.coe_coe] using mem_formEigenspace.1 (heq k) v) hv

/-- *The lower half of Courant–Fischer.* Let $`j u_0, j u_1, \ldots` be a Hilbert basis of {lean}`H`
formed by variational eigenvectors, with eigenvalues $`\lambda_k \ge \lambda_n` for $`k \ge n`. If
$`j v` is orthogonal to $`j u_0, \ldots, j u_{n-1}`, then $`\lambda_n \|j v\|^2 \le q(v)`. This is
{name}`TauCeti.mul_norm_sq_le_re_apply_self_of_forall_inner_eq_zero` for a shifted form. -/
theorem mul_norm_sq_le_energy_of_forall_inner_eq_zero (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V}
    {lam : ℕ → ℝ} {n : ℕ} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : ∀ k, n ≤ k → lam n ≤ lam k)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {v : V}
    (hv : ∀ k < n, ⟪b k, P.inclusion v⟫_𝕜 = 0) :
    lam n * ‖P.inclusion v‖ ^ 2 ≤ P.energy v := by
  -- The shifted form `a + ω ⟪j ·, j ·⟫` is nonnegative, with eigenvalues `λₖ + ω`.
  obtain ⟨ω, hω⟩ := P.exists_re_shiftedForm_nonneg
  have := mul_norm_sq_le_re_apply_self_of_forall_inner_eq_zero
    (B := (ContinuousLinearMap.shiftedForm P.inclusion P.form ω).toLinearMap₁₂)
    (J := (P.inclusion : V →ₗ[𝕜] H)) (shiftedForm_toLinearMap₁₂_eq_star ω) hω b
    (c := lam n + ω) (by simpa only [ContinuousLinearMap.coe_coe] using hb)
    (shiftedForm_apply_of_mem_formEigenspace ω heq) (fun k hk ↦ by
      have hkn : k < n := lt_of_not_ge fun h ↦ by linarith [hlam k h]
      simpa only [ContinuousLinearMap.coe_coe] using hv k hkn)
  rw [re_shiftedForm_toLinearMap₁₂_self, ContinuousLinearMap.coe_coe] at this
  linarith

/-- *The obstacle estimate.* In the setting of
{name}`TauCeti.CompactFormPair.mul_norm_sq_le_energy_of_forall_inner_eq_zero`, every submodule
{lean}`M` of {lean}`V` of dimension at least $`n + 1` contains some $`v \ne 0` with
$`\lambda_n \|j v\|^2 \le q(v)`: the {lean}`n` conditions $`\langle j u_k, j v \rangle = 0`,
$`k < n`, have a nonzero common solution in {lean}`M`. -/
theorem exists_mem_ne_zero_mul_norm_sq_le_energy (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V}
    {lam : ℕ → ℝ} {n : ℕ} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : ∀ k, n ≤ k → lam n ≤ lam k)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {M : Submodule 𝕜 V}
    (hM : n + 1 ≤ Module.finrank 𝕜 M) :
    ∃ v ∈ M, v ≠ 0 ∧ lam n * ‖P.inclusion v‖ ^ 2 ≤ P.energy v := by
  -- The shifted form `a + ω ⟪j ·, j ·⟫` is nonnegative, with eigenvalues `λₖ + ω`.
  obtain ⟨ω, hω⟩ := P.exists_re_shiftedForm_nonneg
  -- `j` is injective, so `j M` has the dimension of `M`.
  have hjM : Module.finrank 𝕜 (M.map (P.inclusion : V →ₗ[𝕜] H)) = Module.finrank 𝕜 M :=
    (Submodule.equivMapOfInjective _ P.injective M).finrank_eq.symm
  obtain ⟨v, hvM, hv0, hv⟩ := exists_mem_apply_ne_zero_mul_norm_sq_le_re_apply_self
    (B := (ContinuousLinearMap.shiftedForm P.inclusion P.form ω).toLinearMap₁₂)
    (J := (P.inclusion : V →ₗ[𝕜] H)) (shiftedForm_toLinearMap₁₂_eq_star ω) hω b
    (fun k hk ↦ by linarith [hlam k hk]) (by simpa only [ContinuousLinearMap.coe_coe] using hb)
    (shiftedForm_apply_of_mem_formEigenspace ω heq) (hjM ▸ hM)
  refine ⟨v, hvM, fun h ↦ hv0 (by simp [h]), ?_⟩
  rw [re_shiftedForm_toLinearMap₁₂_self, ContinuousLinearMap.coe_coe] at hv
  linarith

/-- If the images $`j u_k` are the vectors of a Hilbert basis {lean}`b` of {lean}`H`, they are
orthonormal. -/
theorem orthonormal_inclusion_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H) {u : ι → V}
    (hb : ∀ k, P.inclusion (u k) = b k) : Orthonormal 𝕜 fun k ↦ P.inclusion (u k) := by
  simpa only [hb] using b.orthonormal

/-- If the images $`j u_0, j u_1, \ldots` are orthonormal, then $`u_0, \ldots, u_n` span an
$`(n + 1)`-dimensional submodule of {lean}`V`. -/
theorem finrank_span_eq_of_orthonormal {u : ℕ → V} (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (n : ℕ) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i)) = n + 1 := by
  have hli : LinearIndependent 𝕜 fun i : Fin (n + 1) ↦ u i :=
    LinearIndependent.of_comp (P.inclusion : V →ₗ[𝕜] H) (by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe] using
        (hu.comp _ Fin.val_injective).linearIndependent)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- *Attainment of the min–max value.* For variational eigenvectors $`u_0, u_1, \ldots` with
orthonormal images and eigenvalues $`\lambda_i \le \lambda_n` for $`i \le n`, the supremum of the
Rayleigh quotient over the nonzero vectors of the span of $`u_0, \ldots, u_n` is $`\lambda_n`,
attained at $`u_n`. -/
theorem iSup_rayleigh_span_eq {u : ℕ → V} {lam : ℕ → ℝ} {n : ℕ}
    (hlam : ∀ i ≤ n, lam i ≤ lam n) (hu : Orthonormal 𝕜 fun k ↦ P.inclusion (u k))
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) :
    ⨆ v : {v : V // v ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i) ∧ v ≠ 0},
      P.energy v / ‖P.inclusion v‖ ^ 2 = lam n := by
  have hun : u n ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i) :=
    Submodule.subset_span ⟨Fin.last n, rfl⟩
  have hjun : ‖P.inclusion (u n)‖ = 1 := hu.1 n
  have hun0 : u n ≠ 0 := fun h ↦ by simp [h] at hjun
  have hle (v : {v : V // v ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i) ∧ v ≠ 0}) :
      P.energy v / ‖P.inclusion v‖ ^ 2 ≤ lam n := by
    have hjv := P.norm_inclusion_pos v.property.2
    rw [div_le_iff₀ (by positivity)]
    exact energy_le_mul_norm_sq_of_mem_span hlam hu heq v.property.1
  have : Nonempty
      {v : V // v ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ u i) ∧ v ≠ 0} :=
    ⟨⟨u n, hun, hun0⟩⟩
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨lam n, Set.forall_mem_range.2 hle⟩
    ⟨u n, hun, hun0⟩ ?_)
  simp [hjun, energy_eq_of_mem_formEigenspace (heq n)]

/-- *The Courant–Fischer min–max principle on the form domain.* Let $`j u_0, j u_1, \ldots` be a
Hilbert basis of {lean}`H` formed by variational eigenvectors,
$`a(u_k, v) = \lambda_k \langle j u_k, j v \rangle` for every $`v`, with nondecreasing eigenvalues
$`\lambda_k`. Then $`\lambda_n` is the min–max value
$`\inf_{\dim M = n + 1} \sup_{u \in M,\ u \ne 0} q(u) / \|j u\|^2` of the whole form domain. The
infimum is attained on the span of $`u_0, \ldots, u_n`
({name}`TauCeti.CompactFormPair.iSup_rayleigh_span_eq`).
-/
theorem eigenvalue_eq_rayleighMinMax (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V} {lam : ℕ → ℝ}
    (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (n : ℕ) :
    lam n = P.rayleighMinMax ⊤ n := by
  have hu := orthonormal_inclusion_of_hilbertBasis b hb
  have hspan := finrank_span_eq_of_orthonormal hu n
  refine le_antisymm (le_rayleighMinMax ⟨_, le_top, hspan⟩ fun M _ hM ↦ ?_) ?_
  · obtain ⟨v, hvM, hv0, hv⟩ :=
      exists_mem_ne_zero_mul_norm_sq_le_energy b hb (fun _ hk ↦ hlam hk) heq (M := M) hM.ge
    have hjv := P.norm_inclusion_pos hv0
    exact ⟨v, hvM, hv0, (le_div_iff₀ (by positivity)).2 hv⟩
  · exact (rayleighMinMax_le_iSup le_top hspan).trans
      (iSup_rayleigh_span_eq (fun _ hi ↦ hlam hi) hu heq).le

/-- *The eigenvalues do not depend on the eigenbasis.* Two Hilbert bases of {lean}`H` formed by
variational eigenvectors with nondecreasing eigenvalues have the same eigenvalue sequence. -/
theorem eigenvalue_eq_of_hilbertBasis (b b' : HilbertBasis ℕ 𝕜 H) {u u' : ℕ → V}
    {lam lam' : ℕ → ℝ} (hb : ∀ k, P.inclusion (u k) = b k) (hb' : ∀ k, P.inclusion (u' k) = b' k)
    (hlam : Monotone lam) (hlam' : Monotone lam') (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
    (heq' : ∀ k, u' k ∈ P.formEigenspace (lam' k)) : lam = lam' :=
  funext fun n ↦ (eigenvalue_eq_rayleighMinMax b hb hlam heq n).trans
    (eigenvalue_eq_rayleighMinMax b' hb' hlam' heq' n).symm

end Eigenvectors

end CompactFormPair

end TauCeti
