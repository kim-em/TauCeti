/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.SkewHermitian
public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.Algebra.Star.SelfAdjoint
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec
import TauCeti.LinearAlgebra.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic Heisenberg datum of a CM field

Let $`E` be a CM field with complex conjugation $`x \mapsto \operatorname{conj}(x)`, $`E_{\infty}`
its infinite adeles, $`\mathbb{A}_f` its finite adeles, with the conjugation transported to both,
and let $`\psi_{\infty}`, $`\psi_f` be the standard additive characters of $`E_{\infty}` and
$`\mathbb{A}_f` ({name}`TauCeti.GlobalNumberFields.infiniteAdeleAddChar`,
{name}`TauCeti.GlobalNumberFields.finiteAdeleAddChar`), whose product is the standard character
$`\psi` of $`\mathbb{A} = E_{\infty} \times \mathbb{A}_f`.

Both characters are invariant under conjugation: at an infinite place, conjugation is complex
conjugation in $`E_w \cong \mathbb{C}` and preserves the real part, and on $`\mathbb{A}_f` it is the
transport of finite adeles along an automorphism of $`E`, which preserves
$`\operatorname{Tr}_{E/\mathbb{Q}}` and {forward_lean}`Ô`. Hence both are trivial on the
skew-adjoint adeles ($`\operatorname{conj}(t) = -t`), and for a skew-adjoint $`t` and signs
$`s \in \{\pm 1\}^n`,

* $`\beta_{\infty} (x, y) = \psi_{\infty} (t \cdot y^* \varepsilon_s x)` on $`E_{\infty}^n`, with
  $`\varepsilon_s = \operatorname{diag}(s)`, and
* $`\beta_f (x, y) = \psi_f (t \cdot y^* x)` on $`\mathbb{A}_f^n`

are Heisenberg data ({name}`TauCeti.HeisenbergDatum.ofSkewHermitian`). For $`t \in E` with
$`\operatorname{conj}(t) = -t`, the *adelic Heisenberg datum* of signature $`s` is their product,

$`\beta_s ((x_{\infty}, x_f), (y_{\infty}, y_f)) = \psi_{\infty} (t \cdot y_{\infty}^* \varepsilon_s x_{\infty}) \cdot \psi_f (t \cdot y_f^* x_f)`,

that is $`\beta_s(x, y) = \psi(t \cdot y^* \varepsilon_s x)` on
$`\mathbb{A}^n = E_{\infty}^n \times \mathbb{A}_f^n`, where $`\varepsilon_s` is
$`\operatorname{diag}(s)` at the infinite places and $`1` at the finite places. For
$`t = \tfrac{1}{2} j` with $`j \in E` purely imaginary, this is the Heisenberg datum
$`\psi(\tfrac{1}{2} j \cdot y^* \varepsilon_s x)` of the reproducing model on which the adelic Weil
representation of a hermitian space of signature $`s` acts.

In finite coordinates $`x_f = \alpha z` for a finite adele $`\alpha`, the finite datum of $`t`
becomes the finite datum of $`\alpha(t, \operatorname{conj}(\alpha))`
({forward}`TauCeti.finiteHeisenbergDatum_smul_smul`); for $`t = \tfrac{1}{2} j`, this is the datum
$`\psi_f(\tfrac{1}{2} j \alpha \operatorname{conj}(\alpha) \cdot y^* x)` on $`\mathbb{A}_f^n`.

## Main definitions

* {forward}`TauCeti.infiniteHeisenbergDatum` ι t s: the datum
  $`\psi_{\infty} (t \cdot y^* \varepsilon_s x)` on $`E_{\infty}^{\iota}`.
* {forward}`TauCeti.finiteHeisenbergDatum` ι t: the datum $`\psi_f (t \cdot y^* x)` on
  $`\mathbb{A}_f^{\iota}`.
* {forward}`TauCeti.adelicHeisenbergDatum` ι t s: the adelic Heisenberg datum
  $`\psi(t \cdot y^* \varepsilon_s x)` on $`E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`.
* {forward}`TauCeti.adelicSplitEquiv`: the splitting
  $`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^n` of adelic vectors along a
  bijection $`e : n_1 \oplus n_2 \simeq n`.

## Main results

* {name}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_star`,
  {name}`TauCeti.GlobalNumberFields.infiniteAdeleAddChar_star`: the standard characters are
  invariant under conjugation, and
  {name}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_one_of_mem_skewAdjoint`,
  {name}`TauCeti.GlobalNumberFields.infiniteAdeleAddChar_eq_one_of_mem_skewAdjoint`: they are
  trivial on the skew-adjoint adeles (see
  {module}`TauCeti.NumberTheory.NumberField.CMField.AddChar`).
* {forward}`TauCeti.isLocallyConstant_finiteHeisenbergDatum`: the finite datum is jointly locally
  constant.
* {forward}`TauCeti.finiteHeisenbergDatum_smul_smul`: the finite datum in finite coordinates.
* {forward}`TauCeti.adelicHeisenbergDatum_adelicSplitEquiv`: if $`e` carries the signs $`s` to
  $`s_1` followed by $`s_2`, the adelic datum of $`s` along the splitting is the product of those of
  $`s_1` and $`s_2`.
* {forward}`TauCeti.adelicHeisenbergDatum_adelicMulVec_eq_one`,
  {forward}`TauCeti.adelicHeisenbergDatum_adelicMulVec`: for adelic matrices $`M`, $`N` with
  $`N_{\infty}^* \operatorname{diag}(s) M_{\infty} = 0` and $`N_f^* M_f = 0`, the datum
  $`\beta_s(M u, N v)` is $`1`; if instead
  $`N_{\infty}^* \operatorname{diag}(s) M_{\infty} = \operatorname{diag}(\sigma)` and
  $`N_f^* M_f = 1`, it is $`\beta_{\sigma}(u, v)`.

## Provenance

The adelic Heisenberg datum corresponds to the source's definition New.adelicHeisenberg in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
src/Lib/Weil/Construction/WeilData.lean. The construction here, through the Heisenberg datum of
a skew-hermitian matrix and the conjugation invariance of the standard characters, was written
independently.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti

open GlobalNumberFields

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-! ### The infinite and finite data -/

/-- The Heisenberg datum $`\beta (x, y) = \psi_{\infty} (t \cdot y^* \varepsilon_s x)` on
$`E_{\infty}^{\iota}` of a skew-adjoint infinite adele {lean}`t` and signs {lean}`s`, with
$`\varepsilon_s = \operatorname{diag}(s)`. -/
def infiniteHeisenbergDatum (t : InfiniteAdeleRing E) (ht : t ∈ skewAdjoint (InfiniteAdeleRing E))
    (s : ι → ℤˣ) : HeisenbergDatum (ι → InfiniteAdeleRing E) :=
  HeisenbergDatum.ofSkewHermitian (infiniteAdeleAddChar E) continuous_infiniteAdeleAddChar
    (fun _ ↦ infiniteAdeleAddChar_eq_one_of_mem_skewAdjoint)
    (t • diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
    ((isHermitian_iff_isSelfAdjoint.1 (isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ IsSelfAdjoint.intCast (s i : ℤ)))).smul_mem_skewAdjoint ht)

variable {ι}

@[simp]
theorem infiniteHeisenbergDatum_apply (t : InfiniteAdeleRing E)
    (ht : t ∈ skewAdjoint (InfiniteAdeleRing E)) (s : ι → ℤˣ) (x y : ι → InfiniteAdeleRing E) :
    infiniteHeisenbergDatum ι t ht s x y =
      infiniteAdeleAddChar E (t * (star y ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : _)) *ᵥ x)) := by
  rw [infiniteHeisenbergDatum, HeisenbergDatum.ofSkewHermitian_apply, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

variable (ι) in
/-- The Heisenberg datum $`\beta (x, y) = \psi_f (t \cdot y^* x)` on $`\mathbb{A}_f^{\iota}` of a
skew-adjoint finite adele {lean}`t`. -/
def finiteHeisenbergDatum (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) :
    HeisenbergDatum (ι → 𝔸ᶠ[E]) :=
  HeisenbergDatum.ofSkewHermitian (finiteAdeleAddChar E) continuous_finiteAdeleAddChar
    (fun _ ↦ finiteAdeleAddChar_eq_one_of_mem_skewAdjoint) (t • 1)
    (IsSelfAdjoint.one _ |>.smul_mem_skewAdjoint ht)

@[simp]
theorem finiteHeisenbergDatum_apply (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E])
    (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht x y = finiteAdeleAddChar E (t * (star y ⬝ᵥ x)) := by
  rw [finiteHeisenbergDatum, HeisenbergDatum.ofSkewHermitian_apply, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The finite Heisenberg datum is jointly locally constant in its two arguments. -/
theorem isLocallyConstant_finiteHeisenbergDatum (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) :
    IsLocallyConstant fun p : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]) ↦
      finiteHeisenbergDatum ι t ht p.1 p.2 := by
  simp only [finiteHeisenbergDatum_apply]
  have h : Continuous (fun p : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]) ↦ t * (star p.2 ⬝ᵥ p.1)) :=
    continuous_const.mul (continuous_snd.star.dotProduct continuous_fst)
  exact (isLocallyConstant_finiteAdeleAddChar.comp_continuous h).comp ((↑) : Circle → ℂ)

/-- In finite coordinates $`x = c z`, the finite datum of {lean}`t` is the finite datum of
$`c(t, \operatorname{conj}(c))`: $`\beta_t(c x, c y) = \beta_{c t \operatorname{conj}(c)}(x, y)`. -/
theorem finiteHeisenbergDatum_smul_smul (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) (c : 𝔸ᶠ[E])
    (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht (c • x) (c • y) =
      finiteHeisenbergDatum ι (c * t * star c) (skewAdjoint.conjugate ht c) x y := by
  rw [finiteHeisenbergDatum_apply, finiteHeisenbergDatum_apply, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  ring

/-! ### The adelic Heisenberg datum -/

variable (ι) in
/-- The *adelic Heisenberg datum* of signature {lean}`s` attached to $`t \in E` with
$`\operatorname{conj}(t) = -t`: the Heisenberg datum
$`\beta_s(x, y) = \psi(t \cdot y^* \varepsilon_s x)` on
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`, where $`\psi` is the
standard character of the adeles and $`\varepsilon_s` is $`\operatorname{diag}(s)` at the infinite
places and $`1` at the finite places. It is the product of the infinite datum and the finite datum
of {lean}`t`. For a purely imaginary $`j \in E`, the datum
$`\psi(\tfrac{1}{2} j \cdot y^* \varepsilon_s x)` is the case $`t = \tfrac{1}{2} j`. -/
def adelicHeisenbergDatum (t : E) (ht : t ∈ skewAdjoint E) (s : ι → ℤˣ) :
    HeisenbergDatum ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :=
  (infiniteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht) s).prod
    (finiteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht))

/-- The adelic Heisenberg datum is the product of the infinite and the finite datum. -/
theorem adelicHeisenbergDatum_eq_prod (t : E) (ht : t ∈ skewAdjoint E) (s : ι → ℤˣ) :
    adelicHeisenbergDatum ι t ht s =
      (infiniteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht) s).prod
        (finiteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht)) := by
  rw [adelicHeisenbergDatum]

@[simp]
theorem adelicHeisenbergDatum_apply (t : E) (ht : t ∈ skewAdjoint E) (s : ι → ℤˣ)
    (x y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum ι t ht s x y =
      infiniteAdeleAddChar E (algebraMap E _ t *
        (star y.1 ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : _)) *ᵥ x.1)) *
      finiteAdeleAddChar E (algebraMap E _ t * (star y.2 ⬝ᵥ x.2)) := by
  rw [adelicHeisenbergDatum_eq_prod, HeisenbergDatum.prod_apply, infiniteHeisenbergDatum_apply,
    finiteHeisenbergDatum_apply]

/-! ### The adelic datum along a splitting -/

section Split

variable {n n₁ n₂ : Type*}

section Equiv

omit [IsCMField E]

variable (E) (e : n₁ ⊕ n₂ ≃ n)

/-- The splitting $`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^n` of adelic vectors
along $`e : n_1 \oplus n_2 \simeq n`, in the infinite and finite components: the coordinate at
$`e(\operatorname{inl}(i))` is that of the first part at $`i`, and the coordinate at
$`e(\operatorname{inr}(i))` is that of the second part at $`i`. -/
def adelicSplitEquiv :
    ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) × ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ≃ₜ+
      (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  ((ContinuousLinearEquiv.prodProdProdComm ℤ _ _ _ _).trans
    (((ContinuousLinearEquiv.sumPiEquivProdPi ℤ n₁ n₂ fun _ ↦ InfiniteAdeleRing E).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ InfiniteAdeleRing E) e)).prodCongr
      ((ContinuousLinearEquiv.sumPiEquivProdPi ℤ n₁ n₂ fun _ ↦ 𝔸ᶠ[E]).symm.trans
        (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ 𝔸ᶠ[E]) e)))).toContinuousAddEquiv

@[simp]
theorem adelicSplitEquiv_apply
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    adelicSplitEquiv E e x = (Sum.elim x.1.1 x.2.1 ∘ e.symm, Sum.elim x.1.2 x.2.2 ∘ e.symm) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j | j, rfl⟩ := e.surjective i <;>
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;>
    exact Equiv.piCongrLeft_apply_apply (P := fun _ ↦ _) e _ _

@[simp]
theorem adelicSplitEquiv_symm_apply (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    (adelicSplitEquiv E e).symm x =
      ((x.1 ∘ e ∘ Sum.inl, x.2 ∘ e ∘ Sum.inl), (x.1 ∘ e ∘ Sum.inr, x.2 ∘ e ∘ Sum.inr)) :=
  (rfl)

end Equiv

variable [Fintype n] [Fintype n₁] [Fintype n₂] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}

/-- *The adelic Heisenberg datum along a splitting.* If $`e : n_1 \oplus n_2 \simeq n` carries the
signs {lean}`s` to {lean}`s₁` followed by {lean}`s₂`, then along the splitting of adelic vectors the
adelic datum of the signs {lean}`s` is the product of those of {lean}`s₁` and {lean}`s₂`. -/
theorem adelicHeisenbergDatum_adelicSplitEquiv (t : E) (ht : t ∈ skewAdjoint E)
    (hs : s ∘ e = Sum.elim s₁ s₂)
    (x y : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    adelicHeisenbergDatum n t ht s (adelicSplitEquiv E e x) (adelicSplitEquiv E e y) =
      adelicHeisenbergDatum n₁ t ht s₁ x.1 y.1 * adelicHeisenbergDatum n₂ t ht s₂ x.2 y.2 := by
  have h₁ (i : n₁) : s (e (.inl i)) = s₁ i := congrFun hs (.inl i)
  have h₂ (i : n₂) : s (e (.inr i)) = s₂ i := congrFun hs (.inr i)
  simp only [adelicHeisenbergDatum_apply, dotProduct, mulVec_diagonal, ← e.sum_comp,
    Fintype.sum_sum_type, adelicSplitEquiv_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.star_apply, h₁, h₂, mul_add, AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

end Split

/-! ### The adelic datum through adelic matrices -/

section MulVec

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The datum $`\beta_s(M u, N v)` through the matrices
$`N_{\infty}^* \operatorname{diag}(s) M_{\infty}` and $`N_f^* M_f`: it is
$`\psi_{\infty}(t \cdot v_{\infty}^* (N_{\infty}^* \operatorname{diag}(s) M_{\infty}) u_{\infty}) \cdot \psi_f(t \cdot v_f^* (N_f^* M_f) u_f)`.
-/
private theorem adelicHeisenbergDatum_adelicMulVec_apply {m' : Type*} [Fintype m'] (t : E)
    (ht : t ∈ skewAdjoint E) (s : n → ℤˣ)
    (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E])
    (N : Matrix n m' (InfiniteAdeleRing E) × Matrix n m' 𝔸ᶠ[E])
    (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E]))
    (v : (m' → InfiniteAdeleRing E) × (m' → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (M.adelicMulVec u) (N.adelicMulVec v) =
      infiniteAdeleAddChar E (algebraMap E _ t *
        (star v.1 ⬝ᵥ (N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1) *ᵥ u.1)) *
      finiteAdeleAddChar E (algebraMap E _ t * (star v.2 ⬝ᵥ (N.2ᴴ * M.2) *ᵥ u.2)) := by
  rw [adelicHeisenbergDatum_apply, Prod.adelicMulVec_apply, Prod.adelicMulVec_apply,
    star_dotProduct_conjTranspose_mul_mul_mulVec, star_dotProduct_conjTranspose_mul_mulVec]

/-- *Orthogonal adelic matrices*: if $`N_{\infty}^* \operatorname{diag}(s) M_{\infty} = 0` and
$`N_f^* M_f = 0`, then $`\beta_s(M u, N v) = 1`. -/
theorem adelicHeisenbergDatum_adelicMulVec_eq_one {m' : Type*} [Fintype m'] (t : E)
    (ht : t ∈ skewAdjoint E) {s : n → ℤˣ} {M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]}
    {N : Matrix n m' (InfiniteAdeleRing E) × Matrix n m' 𝔸ᶠ[E]}
    (h₁ : N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1 = 0)
    (h₂ : N.2ᴴ * M.2 = 0) (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E]))
    (v : (m' → InfiniteAdeleRing E) × (m' → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (M.adelicMulVec u) (N.adelicMulVec v) = 1 := by
  rw [adelicHeisenbergDatum_adelicMulVec_apply, h₁, h₂]
  simp

variable [DecidableEq m]

/-- *The adelic datum through adelic matrices*: if
$`N_{\infty}^* \operatorname{diag}(s) M_{\infty} = \operatorname{diag}(\sigma)` and
$`N_f^* M_f = 1`, then $`\beta_s(M u, N v) = \beta_{\sigma}(u, v)`. -/
theorem adelicHeisenbergDatum_adelicMulVec (t : E) (ht : t ∈ skewAdjoint E) {s : n → ℤˣ}
    {σ : m → ℤˣ} {M N : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]}
    (h₁ : N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1 =
      diagonal fun i ↦ ((σ i : ℤ) : InfiniteAdeleRing E))
    (h₂ : N.2ᴴ * M.2 = 1) (u v : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (M.adelicMulVec u) (N.adelicMulVec v) =
      adelicHeisenbergDatum m t ht σ u v := by
  rw [adelicHeisenbergDatum_adelicMulVec_apply, h₁, h₂, one_mulVec, adelicHeisenbergDatum_apply]

/-- The datum $`\beta_1` of the standard signs on $`\mathbb{A}^n` is invariant under
$`(u, v) \mapsto ((t^{-1})^* u, t v)` for $`t \in \operatorname{GL}_n(\mathbb{A})`. -/
theorem adelicHeisenbergDatum_adelicMulVec_conjTranspose_inv (c : E) (hc : c ∈ skewAdjoint E)
    (t : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) (u v : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n c hc 1 (((↑t.1⁻¹ : Matrix n n (InfiniteAdeleRing E))ᴴ,
        (↑t.2⁻¹ : Matrix n n 𝔸ᶠ[E])ᴴ).adelicMulVec u)
      (Prod.adelicMulVec ((↑t.1 : Matrix n n (InfiniteAdeleRing E)), (↑t.2 : Matrix n n 𝔸ᶠ[E])) v) =
      adelicHeisenbergDatum n c hc 1 u v := by
  refine adelicHeisenbergDatum_adelicMulVec c hc ?_ ?_ u v
  · simp [← conjTranspose_mul]
  · simp [← conjTranspose_mul]

end MulVec

end TauCeti
