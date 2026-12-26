/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Basis.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mu_n`-coaction on the affine root chart and the action comparison

For a commutative ring $`A`, an element $`f \in A` and $`n \in \mathbb{N}`, write
$`B = A[t]/(t^n - f)` for the affine root chart and $`H = A[h]/(h^n - 1)` for the coordinate ring of
the group scheme $`\mu_n` of $`n`th roots of unity ($`H` is $`B` at $`f = 1`). The group scheme
$`\mu_n` acts on $`\operatorname{Spec} B` by scaling the root, $`\zeta \cdot t = \zeta t`. In
coordinates this action is the $`A`-algebra map $`\delta : B \to H \otimes_{A} B` with
$`\delta(t) = h \otimes t` ({forward}`TauCeti.rootChartCoaction`), and the action comparison
$`\mu_n \times_A \operatorname{Spec} B \to \operatorname{Spec} B \times_A \operatorname{Spec} B`,
$`(\zeta, x) \mapsto (\zeta x, x)`, has coordinate ring map
$`\Theta : B \otimes_{A} B \to H \otimes_{A} B`, $`b \otimes c \mapsto \delta(b) (1 \otimes c)`
({forward}`TauCeti.rootChartComparison`).

The main results are the sharp criteria for $`\Theta` to be injective, surjective or bijective, over
an arbitrary commutative ring $`A`, for arbitrary $`f` and positive $`n`; no reducedness of $`A` and
no invertibility of $`n` in $`A` is assumed. In the monomial bases, $`\Theta(t^i \otimes t^j)` is
$`f^{\lfloor (i + j) / n \rfloor} \cdot (h^i \otimes t^{(i + j) \bmod n})`, so $`\Theta` permutes
the basis up to the weights $`1` (when $`i + j < n`) and $`f` (when $`n \le i + j`). The weight $`f`
occurs exactly when $`n \ge 2`, so $`\Theta` is injective if and only if $`n = 1` or multiplication
by $`f` on $`A` is injective, and surjective if and only if $`n = 1` or $`f` is a unit. For instance
over $`A = \mathbb{Z}` with $`n = 2` and $`f = 2`, the comparison is injective but not surjective.

The second group of results computes the invariants of the coaction: for $`n \ne 0` an element $`b`
of $`B` satisfies $`\delta(b) = 1 \otimes b` exactly when it is a constant from $`A`, again over an
arbitrary commutative ring $`A`, for arbitrary $`f`, and with $`n` possibly divisible by a residue
characteristic. In the monomial bases $`\delta(t^i) = h^i \otimes t^i`, so the coefficient of $`t^i`
in $`b` is read off at the coordinate $`(i, i)` of $`\delta(b)` and at $`(0, i)` of $`1 \otimes b`.

Finally, for $`n \mid N` there is a divisibility transition $`A[t]/(t^n - f) \to A[t]/(t^N - f)`,
$`t_n \mapsto t_N^{N / n}` ({forward}`TauCeti.rootChartTransition`), the chart map of the transition
from $`N`th roots of $`f` to $`n`th roots, which raises a root to its $`(N / n)`th power. These
transitions compose, are the identity for $`n = N \ne 0`, and are injective for $`N \ne 0`: in the
monomial bases they send $`t^i` to the basis vector $`t_N^{i (N / n)}`.

## Main definitions

* {forward}`TauCeti.rootChart`: the affine root chart $`A[t]/(t^n - f)`.
* {forward}`TauCeti.rootChartCoaction`: the coaction $`\delta : B \to H \otimes_{A} B`,
  $`t \mapsto h \otimes t`.
* {forward}`TauCeti.rootChartComparison`: the action comparison
  $`\Theta : B \otimes_{A} B \to H \otimes_{A} B`.
* {forward}`TauCeti.rootChartInvariantEquiv`: for $`n \ne 0`, the isomorphism of $`A` with the
  invariant subalgebra, the equalizer of $`\delta` and $`b \mapsto 1 \otimes b`.
* {forward}`TauCeti.rootChartTransition`: for $`n \mid N`, the transition
  $`A[t]/(t^n - f) \to A[t]/(t^N - f)`, $`t_n \mapsto t_N^{N / n}`.

## Main results

* {forward}`TauCeti.rootChartComparison_root_pow_tmul_root_pow`: the weighted permutation formula
  $`\Theta(t^i \otimes t^j) = f^{\lfloor (i + j) / n \rfloor} \cdot (h^i \otimes t^{(i + j) \bmod n})`.
* {forward}`TauCeti.rootChartComparison_basis_tensorProduct`: the same formula in the monomial
  bases, exhibiting $`\Theta` as diagonal against a cyclically reindexed target basis.
* {forward}`TauCeti.rootChartComparison_injective_iff`: for $`n \ne 0`, $`\Theta` is injective if
  and only if $`n = 1` or $`f` is left regular.
* {forward}`TauCeti.rootChartComparison_surjective_iff`: for $`n \ne 0`, $`\Theta` is surjective if
  and only if $`n = 1` or $`f` is a unit.
* {forward}`TauCeti.rootChartComparison_bijective_iff`: for $`n \ne 0`, $`\Theta` is bijective if
  and only if $`n = 1` or $`f` is a unit.
* {forward}`TauCeti.rootChartCoaction_repr`: the coordinate of $`\delta(b)` at $`(r, s)` is the
  coefficient of $`t^s` in $`b` when $`r = s`, and $`0` otherwise.
* {forward}`TauCeti.rootChartCoaction_eq_includeRight_iff_repr`: $`\delta(b) = 1 \otimes b` if and
  only if every coefficient of $`b` at a positive power of $`t` vanishes.
* {forward}`TauCeti.rootChartCoaction_eq_includeRight_iff`: for $`n \ne 0`,
  $`\delta(b) = 1 \otimes b` if and only if $`b` is a constant from $`A`.
* {forward}`TauCeti.equalizer_rootChartCoaction_includeRight`: for $`n \ne 0`, the invariant
  subalgebra is $`\bot`.
* {forward}`TauCeti.rootChartTransition_comp_rootChartTransition`,
  {forward}`TauCeti.rootChartTransition_self`: the transitions form a directed system.
* {forward}`TauCeti.rootChartTransition_injective`: for $`N \ne 0`, the transition
  $`A[t]/(t^n - f) \to A[t]/(t^N - f)` is injective.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the character grading
  of the root chart, whose degree-zero part is the coefficient ring, and the divisibility
  transitions of the root charts.
* The Stacks Project, Lemma 59.28.3 (Tag 040N): the finite free cover $`A[t]/(t^n - f)` of
  $`\operatorname{Spec} A` for a unit $`f` and its $`\mu_n`-action.
-/

public section

open Polynomial TensorProduct

namespace TauCeti

/-- The affine root chart $`A[t]/(t^n - f)`, for a commutative ring {lean}`A`, an arbitrary
$`f \in A` and $`n \in \mathbb{N}`. At $`f = 1` it is $`A[h]/(h^n - 1)`, the coordinate ring of
$`\mu_n`. -/
abbrev rootChart (A : Type*) [CommRing A] (f : A) (n : ℕ) :=
  AdjoinRoot (X ^ n - C f : A[X])

variable (A : Type*) [CommRing A] (f : A) (n : ℕ)

/-- The coaction $`\delta : A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f)` of the
coordinate ring of $`\mu_n` on the affine root chart: the {lean}`A`-algebra map with
$`\delta(t) = h \otimes t`. It is the coordinate ring map of the action of $`\mu_n` on
$`\operatorname{Spec} A[t]/(t^n - f)` scaling the root. -/
noncomputable def rootChartCoaction : rootChart A f n →ₐ[A] rootChart A 1 n ⊗[A] rootChart A f n :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, Algebra.TensorProduct.tmul_pow,
      AdjoinRoot.root_X_pow_sub_C_pow, map_one, sub_eq_zero]
    -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
    exact (Algebra.TensorProduct.algebraMap_apply' f).symm)

/-- The coaction sends the root $`t` to $`h \otimes t`. -/
@[simp]
theorem rootChartCoaction_root :
    rootChartCoaction A f n (AdjoinRoot.root _) = AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The coaction fixes constants: $`\delta(a) = 1 \otimes a`. -/
theorem rootChartCoaction_algebraMap (a : A) :
    rootChartCoaction A f n (algebraMap A _ a) = 1 ⊗ₜ algebraMap A _ a := by
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']

/-- The coaction fixes constants, stated with {name}`AdjoinRoot.of`, the simp normal form of
{name}`algebraMap` ({name}`AdjoinRoot.algebraMap_eq`): $`\delta(a) = 1 \otimes a`. -/
@[simp]
theorem rootChartCoaction_of (a : A) :
    rootChartCoaction A f n (AdjoinRoot.of _ a) = 1 ⊗ₜ AdjoinRoot.of _ a := by
  simpa using rootChartCoaction_algebraMap A f n a

/-- The character weight of a root power: the coaction sends $`t^i` to $`h^i \otimes t^i`. -/
theorem rootChartCoaction_root_pow (i : ℕ) :
    rootChartCoaction A f n (AdjoinRoot.root _ ^ i) =
      (AdjoinRoot.root _ ^ i) ⊗ₜ (AdjoinRoot.root _ ^ i) := by
  rw [map_pow, rootChartCoaction_root, Algebra.TensorProduct.tmul_pow]

/-- An {lean}`A`-algebra map $`A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f)` sending
$`t` to $`h \otimes t` is the coaction. -/
theorem eq_rootChartCoaction_of_root
    {ψ : rootChart A f n →ₐ[A] rootChart A 1 n ⊗[A] rootChart A f n}
    (hψ : ψ (AdjoinRoot.root _) = AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _) :
    ψ = rootChartCoaction A f n :=
  AdjoinRoot.algHom_ext (by rw [hψ, rootChartCoaction_root])

/-- The action comparison $`\Theta : B \otimes_{A} B \to H \otimes_{A} B`,
$`b \otimes c \mapsto \delta(b) (1 \otimes c)`, for the affine root chart $`B = A[t]/(t^n - f)` and
$`H = A[h]/(h^n - 1)`. It is the coordinate ring map of the action comparison
$`\mu_n \times_A \operatorname{Spec} B \to \operatorname{Spec} B \times_A \operatorname{Spec} B`,
$`(\zeta, x) \mapsto (\zeta x, x)`. -/
noncomputable def rootChartComparison :
    rootChart A f n ⊗[A] rootChart A f n →ₐ[A] rootChart A 1 n ⊗[A] rootChart A f n :=
  Algebra.TensorProduct.lift (rootChartCoaction A f n) Algebra.TensorProduct.includeRight
    fun _ _ => Commute.all _ _

/-- The action comparison on a pure tensor: $`\Theta(b \otimes c) = \delta(b) (1 \otimes c)`. -/
@[simp]
theorem rootChartComparison_tmul (b c : rootChart A f n) :
    rootChartComparison A f n (b ⊗ₜ c) = rootChartCoaction A f n b * (1 ⊗ₜ c) := by
  rw [rootChartComparison, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.includeRight_apply]

/-- The weighted permutation formula for the action comparison on monomials:
$`\Theta(t^i \otimes t^j) = f^{\lfloor (i + j) / n \rfloor} \cdot (h^i \otimes t^{(i + j) \bmod n})`.
For $`i, j < n` the weight is {lean}`f` when $`n \le i + j` and $`1` otherwise. -/
theorem rootChartComparison_root_pow_tmul_root_pow (i j : ℕ) :
    rootChartComparison A f n ((AdjoinRoot.root _ ^ i) ⊗ₜ (AdjoinRoot.root _ ^ j)) =
      f ^ ((i + j) / n) •
        ((AdjoinRoot.root (X ^ n - C 1 : A[X]) ^ i) ⊗ₜ (AdjoinRoot.root _ ^ ((i + j) % n))) := by
  rw [rootChartComparison_tmul, rootChartCoaction_root_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, ← pow_add, AdjoinRoot.root_X_pow_sub_C_pow_eq_mul_pow_mod n (i + j) f]
  -- Move the weight `f ^ ((i + j) / n)` out of the second factor as a scalar.
  rw [← tmul_smul, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_pow]

section Criteria

variable [NeZero n]

/-- For $`p` in {lean}`Fin n × Fin n`, the weight $`f^{\lfloor (p_1 + p_2) / n \rfloor}` lies in a
class of elements closed under powers of {lean}`f` and containing $`1` for every $`p` exactly when
$`n = 1` or {lean}`f` lies in the class: the weight is {lean}`f` at $`p = (1, n - 1)` once
$`n \ge 2`, and $`1` throughout when $`n = 1`. -/
private theorem forall_pow_div_iff {P : A → Prop} (hpow : ∀ k, P f → P (f ^ k)) (hone : P 1) :
    (∀ p : Fin n × Fin n, P (f ^ (((p.1 : ℕ) + p.2) / n))) ↔ n = 1 ∨ P f := by
  have hn := NeZero.ne n
  refine ⟨fun h => or_iff_not_imp_left.2 fun hn1 => ?_, ?_⟩
  · have := h (⟨1, by omega⟩, ⟨n - 1, by omega⟩)
    rwa [show (1 + (n - 1)) / n = 1 by rw [Nat.add_sub_cancel' (by omega), Nat.div_self (by omega)],
      pow_one] at this
  · rintro (rfl | hf) p
    · have h1 := p.1.isLt
      have h2 := p.2.isLt
      rwa [show ((p.1 : ℕ) + p.2) / 1 = 0 by omega, pow_zero]
    · exact hpow _ hf

/-- The action comparison sends each monomial $`t^i \otimes t^j` of the source basis to
$`f^{(i + j) / n}` times the monomial $`h^i \otimes t^{i + j}` of the target basis, the exponent of
$`t` read modulo {lean}`n`. -/
theorem rootChartComparison_basis_tensorProduct [Nontrivial A] (p : Fin n × Fin n) :
    rootChartComparison A f n ((AdjoinRoot.basisXPowSubC n f).tensorProduct
        (AdjoinRoot.basisXPowSubC n f) p) =
      f ^ (((p.1 : ℕ) + p.2) / n) • (((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct
        (AdjoinRoot.basisXPowSubC n f)).reindex
          (Equiv.prodShear (Equiv.refl _) Equiv.addLeft).symm p) := by
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.tensorProduct_apply',
    Module.Basis.tensorProduct_apply']
  simp only [AdjoinRoot.basisXPowSubC_apply, Equiv.prodShear_apply, Equiv.refl_apply,
    Equiv.coe_addLeft, Fin.val_add]
  exact rootChartComparison_root_pow_tmul_root_pow A f n _ _

/-- *Sharp injectivity criterion.* For $`n \ne 0`, the action comparison
$`A[t]/(t^n - f) \otimes_{A} A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f)` is
injective if and only if $`n = 1` or multiplication by {lean}`f` on {lean}`A` is injective. -/
theorem rootChartComparison_injective_iff :
    Function.Injective (rootChartComparison A f n) ↔ n = 1 ∨ IsLeftRegular f := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n ⊗[A] rootChart A f n)
    exact iff_of_true (Function.injective_of_subsingleton _)
      (Or.inr fun _ _ _ => Subsingleton.elim _ _)
  | inr _ =>
    rw [← forall_pow_div_iff A f n (fun k hf => hf.pow k) isRegular_one.left]
    exact Module.Basis.injective_iff_forall_isLeftRegular_of_apply_eq_smul _ _
      (g := (rootChartComparison A f n).toLinearMap)
      (rootChartComparison_basis_tensorProduct A f n)

/-- *Sharp surjectivity criterion.* For $`n \ne 0`, the action comparison
$`A[t]/(t^n - f) \otimes_{A} A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f)` is
surjective if and only if $`n = 1` or {lean}`f` is a unit. -/
theorem rootChartComparison_surjective_iff :
    Function.Surjective (rootChartComparison A f n) ↔ n = 1 ∨ IsUnit f := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A 1 n ⊗[A] rootChart A f n)
    exact iff_of_true (Function.surjective_to_subsingleton _) (Or.inr (isUnit_of_subsingleton f))
  | inr _ =>
    rw [← forall_pow_div_iff A f n (fun k hf => hf.pow k) isUnit_one]
    exact Module.Basis.surjective_iff_forall_isUnit_of_apply_eq_smul _ _
      (g := (rootChartComparison A f n).toLinearMap)
      (rootChartComparison_basis_tensorProduct A f n)

/-- *Sharp bijectivity criterion.* For $`n \ne 0`, the action comparison
$`A[t]/(t^n - f) \otimes_{A} A[t]/(t^n - f) \to A[h]/(h^n - 1) \otimes_{A} A[t]/(t^n - f)` is
bijective if and only if $`n = 1` or {lean}`f` is a unit; invertibility of {lean}`n` in {lean}`A` is
not needed. -/
theorem rootChartComparison_bijective_iff :
    Function.Bijective (rootChartComparison A f n) ↔ n = 1 ∨ IsUnit f := by
  rw [Function.Bijective, rootChartComparison_injective_iff, rootChartComparison_surjective_iff]
  exact ⟨And.right, fun h => ⟨h.imp_right IsUnit.isRegular |>.imp_right IsRegular.left, h⟩⟩

end Criteria

section Invariants

/-! ### The invariants of the coaction

An element $`b` of the root chart is invariant under $`\mu_n` when $`\delta(b) = 1 \otimes b`.
Writing $`b = \sum_i c_i t^i` in the monomial basis, the coefficient $`c_i` sits at the coordinate
$`(i, i)` of $`\delta(b)` (the character $`h^i` is attached to $`t^i`) and at $`(0, i)` of
$`1 \otimes b`. Comparing the diagonal coordinates shows that the invariant elements are exactly the
constants. The argument reads off character coordinates over $`A` itself; it neither divides by $`n`
nor evaluates at field-valued points of $`\mu_n`, so it holds over the zero ring, with nilpotent
$`f`, and when $`n` is divisible by a residue characteristic. -/

variable [NeZero n]

/-- The diagonal character coordinates of the coaction: in the monomial bases, the coordinate of
$`\delta(b)` at $`(r, s)` is the coefficient of $`t^s` in {lean}`b` when $`r = s`, and $`0`
otherwise. -/
theorem rootChartCoaction_repr [Nontrivial A] (b : rootChart A f n) (r s : Fin n) :
    ((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct (AdjoinRoot.basisXPowSubC n f)).repr
        (rootChartCoaction A f n b) (r, s) =
      if r = s then (AdjoinRoot.basisXPowSubC n f).repr b s else 0 := by
  conv_lhs => rw [← (AdjoinRoot.basisXPowSubC n f).sum_repr b]
  simp only [map_sum, map_smul, AdjoinRoot.basisXPowSubC_apply, rootChartCoaction_root_pow]
  by_cases h : r = s <;> simp [h, Finsupp.single_apply, eq_comm]

/-- *Invariant coefficients.* In the monomial basis $`1, t, \ldots, t^{n-1}`, an element {lean}`b`
of the affine root chart satisfies $`\delta(b) = 1 \otimes b` if and only if its coefficient of
$`t^i` vanishes for every $`i \ne 0`. -/
theorem rootChartCoaction_eq_includeRight_iff_repr [Nontrivial A] (b : rootChart A f n) :
    rootChartCoaction A f n b = Algebra.TensorProduct.includeRight b ↔
      ∀ i : Fin n, i ≠ 0 → (AdjoinRoot.basisXPowSubC n f).repr b i = 0 := by
  -- The coordinate of `1 ⊗ b` at `(r, s)` is the coefficient of `tˢ` when `r = 0`, else `0`.
  have hb (r s : Fin n) :
      ((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct (AdjoinRoot.basisXPowSubC n f)).repr
          (Algebra.TensorProduct.includeRight b) (r, s) =
        if r = 0 then (AdjoinRoot.basisXPowSubC n f).repr b s else 0 := by
    by_cases h : r = 0 <;> simp [h]
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have := congr(((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct
      (AdjoinRoot.basisXPowSubC n f)).repr $h (i, i))
    simpa [rootChartCoaction_repr, hb, hi] using this
  · refine Module.Basis.ext_elem
      ((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct (AdjoinRoot.basisXPowSubC n f))
      fun ⟨r, s⟩ => ?_
    rw [rootChartCoaction_repr, hb]
    split_ifs with hrs hr hr
    · rfl
    · exact h s (hrs ▸ hr)
    · exact (h s fun hs => hrs (hr.trans hs.symm)).symm
    · rfl

/-- *Invariants of the affine root chart.* For $`n \ne 0`, an element {lean}`b` of $`A[t]/(t^n - f)`
is fixed by the $`\mu_n`-coaction, $`\delta(b) = 1 \otimes b`, if and only if it is a constant from
{lean}`A`. This holds for every commutative ring {lean}`A` and every $`f \in A`, with no reducedness
of {lean}`A` and no invertibility of {lean}`n`. -/
theorem rootChartCoaction_eq_includeRight_iff (b : rootChart A f n) :
    rootChartCoaction A f n b = Algebra.TensorProduct.includeRight b ↔
      b ∈ (algebraMap A (rootChart A f n)).range := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n)
    have := Module.subsingleton A (rootChart A 1 n ⊗[A] rootChart A f n)
    exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  | inr _ =>
    refine ⟨fun h => ⟨(AdjoinRoot.basisXPowSubC n f).repr b 0, ?_⟩, ?_⟩
    · refine (AdjoinRoot.basisXPowSubC n f).ext_elem fun i => ?_
      rw [Algebra.algebraMap_eq_smul_one, map_smul, AdjoinRoot.basisXPowSubC_repr_one]
      by_cases hi : i = 0
      · simp [hi]
      · simp [Ne.symm hi,
          (rootChartCoaction_eq_includeRight_iff_repr A f n b).1 h i hi]
    · rintro ⟨a, rfl⟩
      exact rootChartCoaction_algebraMap A f n a

/-- For $`n \ne 0`, the invariant subalgebra of the affine root chart, the equalizer of the coaction
$`\delta` and $`b \mapsto 1 \otimes b`, is the subalgebra $`\bot` of constants. -/
theorem equalizer_rootChartCoaction_includeRight :
    AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight = ⊥ := by
  ext b
  rw [AlgHom.mem_equalizer, rootChartCoaction_eq_includeRight_iff, Algebra.mem_bot,
    RingHom.mem_range, Set.mem_range]

/-- For $`n \ne 0`, the coefficient ring {lean}`A` is isomorphic, by the structure map, to the
invariant subalgebra of the affine root chart, the equalizer of the coaction $`\delta` and
$`b \mapsto 1 \otimes b`. -/
noncomputable def rootChartInvariantEquiv :
    A ≃ₐ[A] AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight :=
  ((Subalgebra.equivOfEq _ _ (equalizer_rootChartCoaction_includeRight A f n)).trans
    (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective A (rootChart A f n)))).symm

/-- The invariant attached to $`a \in A` by {name}`TauCeti.rootChartInvariantEquiv` is the constant
{lean}`a`. -/
@[simp]
theorem coe_rootChartInvariantEquiv_apply (a : A) :
    (rootChartInvariantEquiv A f n a : rootChart A f n) = algebraMap A _ a :=
  -- An `A`-algebra equivalence commutes with the structure maps, and `algebraMap A A a` is `a`.
  congrArg Subtype.val ((rootChartInvariantEquiv A f n).commutes a)

/-- An invariant element of the affine root chart is the constant given by its coefficient under
{name}`TauCeti.rootChartInvariantEquiv`. Not {attr}`@[simp]`: {name}`algebraMap` is not in simp
normal form here ({name}`AdjoinRoot.algebraMap_eq`). -/
theorem algebraMap_rootChartInvariantEquiv_symm
    (x : AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight) :
    algebraMap A (rootChart A f n) ((rootChartInvariantEquiv A f n).symm x) = x := by
  rw [← coe_rootChartInvariantEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The coefficient of an invariant element {lean}`x` under {name}`TauCeti.rootChartInvariantEquiv`
is {lean}`a` exactly when {lean}`x` is the constant {lean}`a`. -/
theorem rootChartInvariantEquiv_symm_eq_iff
    (x : AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight) (a : A) :
    (rootChartInvariantEquiv A f n).symm x = a ↔ (x : rootChart A f n) = algebraMap A _ a := by
  rw [AlgEquiv.symm_apply_eq, ← coe_rootChartInvariantEquiv_apply, Subtype.ext_iff, eq_comm]

end Invariants

section Transition

/-! ### Divisibility transitions -/

/-- For $`n \mid N`, the divisibility transition $`A[t]/(t^n - f) \to A[t]/(t^N - f)` is the
{lean}`A`-algebra map sending the root $`t_n` to $`t_N^{N / n}`. It is the chart map of the
transition from {lean}`N`th roots of {lean}`f` to {lean}`n`th roots, taking a root to its
$`(N / n)`th power. -/
noncomputable def rootChartTransition {n N : ℕ} (h : n ∣ N) :
    rootChart A f n →ₐ[A] rootChart A f N :=
  (AdjoinRoot.algHomEquiv _ _).symm ⟨AdjoinRoot.root _ ^ (N / n), by
    simp [← pow_mul, Nat.div_mul_cancel h]⟩

variable {A f}

/-- The divisibility transition sends the root $`t_n` to $`t_N^{N / n}`. -/
@[simp]
theorem rootChartTransition_root {n N : ℕ} (h : n ∣ N) :
    rootChartTransition A f h (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (N / n) :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

/-- The divisibility transition fixes constants. -/
@[simp]
theorem rootChartTransition_of {n N : ℕ} (h : n ∣ N) (a : A) :
    rootChartTransition A f h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
  (rootChartTransition A f h).commutes a

/-- An {lean}`A`-algebra map $`A[t]/(t^n - f) \to A[t]/(t^N - f)` sending $`t_n` to $`t_N^{N / n}`
is the divisibility transition. -/
theorem eq_rootChartTransition_of_root {n N : ℕ} (h : n ∣ N)
    {ψ : rootChart A f n →ₐ[A] rootChart A f N}
    (hψ : ψ (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (N / n)) :
    ψ = rootChartTransition A f h :=
  AdjoinRoot.algHom_ext (by rw [hψ, rootChartTransition_root])

/-- For $`n \ne 0`, the transition from $`A[t]/(t^n - f)` to itself is the identity. (For $`n = 0`
it sends the root to $`1`.) -/
@[simp]
theorem rootChartTransition_self {n : ℕ} [NeZero n] (h : n ∣ n) :
    rootChartTransition A f h = AlgHom.id A _ :=
  (eq_rootChartTransition_of_root h (by
    rw [AlgHom.id_apply, Nat.div_self (NeZero.pos n), pow_one])).symm

/-- The divisibility transitions compose: for $`n \mid N \mid K`, the composite
$`A[t]/(t^n - f) \to A[t]/(t^N - f) \to A[t]/(t^K - f)` is the transition for $`n \mid K`. -/
theorem rootChartTransition_comp_rootChartTransition {n N K : ℕ} (hnN : n ∣ N) (hNK : N ∣ K) :
    (rootChartTransition A f hNK).comp (rootChartTransition A f hnN) =
      rootChartTransition A f (hnN.trans hNK) :=
  eq_rootChartTransition_of_root _ (by
    rw [AlgHom.comp_apply, rootChartTransition_root, map_pow, rootChartTransition_root, ← pow_mul,
      Nat.div_mul_div hNK hnN])

/-- The divisibility transitions compose, elementwise. -/
@[simp]
theorem rootChartTransition_rootChartTransition {n N K : ℕ} (hnN : n ∣ N) (hNK : N ∣ K)
    (x : rootChart A f n) :
    rootChartTransition A f hNK (rootChartTransition A f hnN x) =
      rootChartTransition A f (hnN.trans hNK) x := by
  rw [← rootChartTransition_comp_rootChartTransition hnN hNK, AlgHom.comp_apply]

/-- For $`N \ne 0` and $`n \mid N`, the divisibility transition $`A[t]/(t^n - f) \to A[t]/(t^N - f)`
is injective, over every commutative ring {lean}`A` and for every {lean}`f`: it sends the monomial
basis vector $`t^i` ($`i < n`) to the monomial basis vector $`t_N^{i (N / n)}`, and these are
distinct. (For $`N = 0` the target is $`A[t]/(1 - f)`, which is zero when $`f = 0`.) -/
theorem rootChartTransition_injective {n N : ℕ} [NeZero N] (h : n ∣ N) :
    Function.Injective (rootChartTransition A f h) := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n)
    exact Function.injective_of_subsingleton _
  | inr _ =>
    obtain ⟨m, rfl⟩ := h
    have hm : m ≠ 0 := right_ne_zero_of_mul (NeZero.ne (n * m))
    have : NeZero n := ⟨left_ne_zero_of_mul (NeZero.ne (n * m))⟩
    -- The transition sends the `i`th basis vector to the `(i * m)`th one.
    let e : Fin n → Fin (n * m) := fun i => ⟨i * m, Nat.mul_lt_mul_of_pos_right i.isLt
      (Nat.pos_of_ne_zero hm)⟩
    have he : Function.Injective e := fun i j hij =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm) (Fin.val_eq_of_eq hij))
    have hb : (rootChartTransition A f ⟨m, rfl⟩).toLinearMap ∘ AdjoinRoot.basisXPowSubC n f =
        AdjoinRoot.basisXPowSubC (n * m) f ∘ e := by
      funext i
      simp [e, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero (NeZero.ne n)), ← pow_mul,
        mul_comm]
    refine LinearMap.injective_of_linearIndependent
      (f := (rootChartTransition A f ⟨m, rfl⟩).toLinearMap)
      (AdjoinRoot.basisXPowSubC n f).span_eq ?_
    rw [hb]
    exact (AdjoinRoot.basisXPowSubC (n * m) f).linearIndependent.comp e he

end Transition

end TauCeti
