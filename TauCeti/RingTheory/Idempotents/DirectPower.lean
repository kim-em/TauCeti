/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# A principal left ideal as a finite direct power of another

Let $`A` be a semiring, $`f` an idempotent of $`A` and $`\iota` a finite type. Suppose given
elements $`g_a \in Af` and $`t_a \in Ae`, for $`a : \iota`, with

* $`t_a g_b = \delta_{ab} f` for all $`a`, $`b`, and
* $`\sum_a g_a t_a = e`.

Then $`e` is idempotent, and {forward}`TauCeti.piSpanSingletonLinearEquiv` identifies the left ideal
$`Ae` with the direct power $`(Af)^{\iota}`, by $`x \mapsto (x g_a)_a`, with inverse
$`(h_a)_a \mapsto \sum_a h_a t_a`. Equivalently, $`e` is the sum of the orthogonal idempotents
$`g_a t_a`, each equivalent to $`f`.

Conversely, every isomorphism of left $`A`-modules $`Ae \simeq (Af)^{\iota}` between left ideals of
idempotents is of this form ({forward}`TauCeti.exists_mul_eq_ite_and_sum_mul_eq_of_linearEquiv`):
$`g_a` is the $`a`-th component of the image of $`e`, and $`t_a` is the preimage of $`f` placed in
position $`a`. This turns an abstract decomposition of a regular module into elements, which then
transport along ring homomorphisms; this is how the decomposition of a nilHecke algebra into divided
powers passes to the quiver Hecke algebras containing it as a corner.

The same elements split every left $`A`-module $`M`: {forward}`TauCeti.smulTopPiLinearEquiv`
identifies the piece $`e \cdot M` with $`(f \cdot M)^{\iota}`, by $`x \mapsto (t_a x)_a`, with
inverse $`(y_a)_a \mapsto \sum_a g_a y_a`. This is the form in which a decomposition of an
idempotent passes to the functors $`M \mapsto eM` cutting out a piece of a module.

The case of a single summand is the classical criterion $`Ae \cong Af` iff $`e = gt`, $`f = tg` for
some $`g \in eAf`, $`t \in fAe` (Lam, Proposition 21.20).

## References

* T. Y. Lam, _A First Course in Noncommutative Rings_, 2nd ed., GTM 131, Springer (2001), §21.
-/

public section

namespace TauCeti

variable {A : Type*} [Semiring A] {ι : Type*} [Fintype ι] [DecidableEq ι] {e f : A}
  {g t : ι → A}

section OfElements

variable (hg : ∀ a, g a * f = g a) (htg : ∀ a b, t a * g b = if a = b then f else 0)
  (hgt : ∑ a, g a * t a = e)

include hg htg hgt in
/-- If $`\sum_a g_a t_a = e`, with $`g_a f = g_a` and $`t_a g_b = \delta_{ab} f`, then {lean}`e` is
idempotent. -/
theorem isIdempotentElem_of_sum_mul_eq : IsIdempotentElem e := by
  have hab (a b : ι) : g a * t a * (g b * t b) = if a = b then g a * t a else 0 := by
    rw [mul_assoc, ← mul_assoc (t a), htg]
    split_ifs with h
    · subst h; rw [← mul_assoc, hg]
    · simp
  rw [IsIdempotentElem, ← hgt, Finset.sum_mul_sum]
  simp [hab]

variable (ht : ∀ a, t a * e = t a) (hf : IsIdempotentElem f)

include htg hgt ht in
/-- Each $`t_a` lies in $`fA`. -/
theorem mul_eq_self_of_mul_eq_ite (a : ι) : f * t a = t a := by
  conv_rhs => rw [← ht a, ← hgt, Finset.mul_sum]
  simp only [← mul_assoc, htg, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include hg htg hgt in
/-- Each $`g_a` lies in $`eA`. -/
theorem mul_eq_self_of_sum_mul_eq (a : ι) : e * g a = g a := by
  rw [← hgt, Finset.sum_mul]
  simp only [mul_assoc, htg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg]

include hg htg hgt ht hf in
/-- *Splitting $`Ae` as $`(Af)^{\iota}`.* Given $`g_a \in Af` and $`t_a \in Ae` with
$`t_a g_b = \delta_{ab} f` and $`\sum_a g_a t_a = e`, the map $`x \mapsto (x g_a)_a` is an
isomorphism of left modules $`Ae \simeq (Af)^{\iota}`, with inverse
$`(h_a)_a \mapsto \sum_a h_a t_a`. -/
def piSpanSingletonLinearEquiv :
    (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A)) where
  toFun x a := ⟨x * g a, (mem_span_singleton_iff_mul_eq_self hf).2 (by rw [mul_assoc, hg])⟩
  map_add' x x' := funext fun a => Subtype.ext (by simp [add_mul])
  map_smul' c x := funext fun a => Subtype.ext (by simp [mul_assoc])
  invFun h := ⟨∑ a, h a * t a, Submodule.sum_mem _ fun a _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨t a, ht a⟩)⟩
  left_inv x := by
    have hx := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_sum_mul_eq hg htg hgt)).1 x.property
    ext
    simp [mul_assoc, ← Finset.mul_sum, hgt, hx]
  right_inv h := by
    funext a
    ext
    simp only [Finset.sum_mul, mul_assoc, htg, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (mem_span_singleton_iff_mul_eq_self hf).1 (h a).property

@[simp]
theorem coe_piSpanSingletonLinearEquiv_apply (x : (Ideal.span {e} : Ideal A)) (a : ι) :
    (piSpanSingletonLinearEquiv hg htg hgt ht hf x a : A) = (x : A) * g a :=
  (rfl)

@[simp]
theorem coe_piSpanSingletonLinearEquiv_symm_apply (h : ι → (Ideal.span {f} : Ideal A)) :
    ((piSpanSingletonLinearEquiv hg htg hgt ht hf).symm h : A) = ∑ a, (h a : A) * t a :=
  (rfl)

section Module

open scoped Pointwise

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module A M] [Module S M]
  [SMulCommClass A S M]

include hg htg hgt ht hf in
/-- *Splitting $`eM` as $`(fM)^{\iota}`.* Given $`g_a \in Af` and $`t_a \in Ae` with
$`t_a g_b = \delta_{ab} f` and $`\sum_a g_a t_a = e`, the map $`x \mapsto (t_a x)_a` is an
isomorphism $`e \cdot M \simeq (f \cdot M)^{\iota}` for every left {lean}`A`-module {lean}`M`, with
inverse $`(y_a)_a \mapsto \sum_a g_a y_a`. It is linear over every ring {lean}`S` whose action on
{lean}`M` commutes with that of {lean}`A`. -/
def smulTopPiLinearEquiv :
    ↥(e • (⊤ : Submodule S M)) ≃ₗ[S] (ι → ↥(f • (⊤ : Submodule S M))) where
  toFun x a := ⟨t a • (x : M),
    smul_mem_smul_top_of_mul_eq_self (mul_eq_self_of_mul_eq_ite htg hgt ht a) _⟩
  map_add' x x' := funext fun a => Subtype.ext (smul_add _ _ _)
  map_smul' c x := funext fun a => Subtype.ext (smul_comm _ _ _)
  invFun y := ⟨∑ a, g a • (y a : M), Submodule.sum_mem _ fun a _ =>
    smul_mem_smul_top_of_mul_eq_self (mul_eq_self_of_sum_mul_eq hg htg hgt a) _⟩
  left_inv x := by
    ext
    simp only [smul_smul, ← Finset.sum_smul, hgt,
      (isIdempotentElem_of_sum_mul_eq hg htg hgt).smul_eq_self_of_mem_smul_top x.property]
  right_inv y := by
    funext a
    ext
    simp only [Finset.smul_sum, smul_smul, htg, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact hf.smul_eq_self_of_mem_smul_top (y a).property

@[simp]
theorem coe_smulTopPiLinearEquiv_apply (x : ↥(e • (⊤ : Submodule S M))) (a : ι) :
    (smulTopPiLinearEquiv hg htg hgt ht hf x a : M) = t a • (x : M) :=
  (rfl)

@[simp]
theorem coe_smulTopPiLinearEquiv_symm_apply (y : ι → ↥(f • (⊤ : Submodule S M))) :
    ((smulTopPiLinearEquiv hg htg hgt ht hf).symm y : M) = ∑ a, g a • (y a : M) :=
  (rfl)

end Module

end OfElements

section OfLinearEquiv

variable (φ : (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A)))

omit [Fintype ι] in
/-- For an isomorphism $`\varphi : Ae \simeq (Af)^{\iota}`, the preimage $`t_a` of {lean}`f` in
position {lean}`a` and the components $`g_b` of $`\varphi e` satisfy $`t_a g_b = \delta_{ab} f`. -/
theorem coe_symm_single_mul_coe_apply_eq_ite (he : IsIdempotentElem e) (a b : ι) :
    (φ.symm (Pi.single a (spanSingletonGenerator f)) : A) * (φ (spanSingletonGenerator e) b : A) =
      if a = b then f else 0 := by
  -- The `b`-th component of `φ` is right multiplication by `g_b`.
  have h := coe_apply_eq_mul_apply_generator he ((LinearMap.proj b).comp φ.toLinearMap)
    (φ.symm (Pi.single a (spanSingletonGenerator f)))
  simpa [Pi.single_apply, eq_comm, apply_ite Subtype.val] using h.symm

/-- For an isomorphism $`\varphi : Ae \simeq (Af)^{\iota}`, the components $`g_a` of $`\varphi e`
and the preimages $`t_a` of {lean}`f` in position $`a` satisfy $`\sum_a g_a t_a = e`. -/
theorem sum_coe_apply_mul_coe_symm_single_eq (hf : IsIdempotentElem f) :
    ∑ a, (φ (spanSingletonGenerator e) a : A) *
      (φ.symm (Pi.single a (spanSingletonGenerator f)) : A) = e := by
  -- `φ e = ∑ₐ gₐ • Pi.single a f`.
  have hφe : φ (spanSingletonGenerator e) =
      ∑ a, (φ (spanSingletonGenerator e) a : A) • Pi.single a (spanSingletonGenerator f) := by
    conv_lhs => rw [← Finset.univ_sum_single (φ (spanSingletonGenerator e))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Pi.single_smul, smul_spanSingletonGenerator hf]
  have h := congrArg (Subtype.val : _ → A) (φ.symm_apply_apply (spanSingletonGenerator e))
  rw [hφe, map_sum] at h
  simpa only [map_smul, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
    coe_spanSingletonGenerator] using h

end OfLinearEquiv

/-- *Every isomorphism $`Ae \simeq (Af)^{\iota}` comes from elements.* For idempotents {lean}`e` and
{lean}`f`, an isomorphism of left modules $`Ae \simeq (Af)^{\iota}` yields $`g_a \in Af` and
$`t_a \in Ae` with $`t_a g_b = \delta_{ab} f` and $`\sum_a g_a t_a = e`: the $`g_a` are the
components of the image of {lean}`e`, and $`t_a` is the preimage of {lean}`f` in position $`a`
({name}`TauCeti.coe_symm_single_mul_coe_apply_eq_ite`,
{name}`TauCeti.sum_coe_apply_mul_coe_symm_single_eq`).
-/
theorem exists_mul_eq_ite_and_sum_mul_eq_of_linearEquiv (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f)
    (φ : (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A))) :
    ∃ g t : ι → A, (∀ a, g a * f = g a) ∧ (∀ a, t a * e = t a) ∧
      (∀ a b, t a * g b = if a = b then f else 0) ∧ ∑ a, g a * t a = e :=
  ⟨fun a => φ (spanSingletonGenerator e) a,
    fun a => φ.symm (Pi.single a (spanSingletonGenerator f)),
    fun a => (mem_span_singleton_iff_mul_eq_self hf).1 (φ _ a).property,
    fun _ => (mem_span_singleton_iff_mul_eq_self he).1 (φ.symm _).property,
    coe_symm_single_mul_coe_apply_eq_ite φ he, sum_coe_apply_mul_coe_symm_single_eq φ hf⟩

end TauCeti
