/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Fredholm.OrthogonalSplitting
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Data.Nat.Choose.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated derivatives of the orthogonal kernel projections and right inverses

Let $`T(t)`, continuous $`\mathbb{R}`-linear maps from $`E` to $`F`, be a family of real operators
between Banach spaces, $`C^n` at $`t_0`, with $`T t_0` Fredholm and onto, and let $`\iota`, a
continuous $`\mathbb{R}`-linear map from $`E` to $`H`, be injective into a Hilbert space. Write
$`\pi t` for the projection onto $`\ker(T(t))` along its $`\iota`-orthogonal complement
({name}`ContinuousLinearMap.orthogonalKerProjection`) and $`Q(t)` for the right inverse of $`T(t)`
with values in that complement ({name}`ContinuousLinearMap.orthogonalRightInverse`), and $`T_i`,
$`\pi_i`, $`Q_i` for the $`i`-th derivatives of $`T`, $`\pi`, $`Q` at $`t_0`. Near $`t_0` these
satisfy

$`T t \circ Q t = 1`, $`T t \circ \pi t = 0`, $`\pi t \circ \pi t = \pi t`,
$`\langle \iota(Q(t)(y)), \iota(\pi(t)(e)) \rangle = 0`,
$`\langle \iota(\pi(t)(e)), \iota(e') \rangle = \langle \iota(e), \iota(\pi(t)(e')) \rangle`,

the last because an orthogonal projection is symmetric for the $`\iota`-pairing
({name}`ContinuousLinearMap.IsOrthogonalKerProjection.inner_apply_left_eq_right`). Differentiating
each identity $`n` times by Leibniz's rule ({name}`ContinuousLinearMap.iteratedDeriv_of_bilinear`)
gives the identities of this file, which determine $`Q_n` and $`\pi_n` from the derivatives of lower
order:

* $`T_0(Q_n y) = -\sum_{i < n} \binom{n}{i} T_{n-i}(Q_i y)` for $`n \ge 1`, so the component of
  $`Q_n y` in the $`\iota`-orthogonal complement of $`\ker T_0` is
  $`Q_n y - \pi_0(Q_n y) = -Q_0\left(\sum_{i < n} \binom{n}{i} T_{n-i}(Q_i y)\right)`
  ({forward (full := ContinuousLinearMap.IsFredholm.sub_orthogonalKerProjection_iteratedDeriv_orthogonalRightInverse_apply)}`IsFredholm.sub_orthogonalKerProjection_iteratedDeriv_orthogonalRightInverse_apply`);
* its kernel component is determined by the pairings with $`k \in \ker T_0`,
  $`\langle \iota(Q_n y), \iota(k) \rangle = -\sum_{i < n} \binom{n}{i} \langle \iota(Q_i y), \iota(\pi_{n-i} k) \rangle`
  ({forward (full := ContinuousLinearMap.IsFredholm.inner_iteratedDeriv_orthogonalRightInverse_apply)}`IsFredholm.inner_iteratedDeriv_orthogonalRightInverse_apply`);
* likewise $`\pi_n e - \pi_0(\pi_n e) = -Q_0\left(\sum_{i < n} \binom{n}{i} T_{n-i}(\pi_i e)\right)`
  ({forward (full := ContinuousLinearMap.IsFredholm.sub_orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_apply)}`IsFredholm.sub_orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_apply`);
* on the kernel, $`\pi_0(\pi_{m+1} k) = -\sum_{i < m} \binom{m+1}{i+1} \pi_{i+1}(\pi_{m-i} k)`
  ({forward (full := ContinuousLinearMap.IsFredholm.orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_of_mem_ker)}`IsFredholm.orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_of_mem_ker`),
  and the pairings of $`\pi_n` are symmetric
  ({forward (full := ContinuousLinearMap.IsFredholm.inner_iteratedDeriv_orthogonalKerProjection_apply_left_eq_right)}`IsFredholm.inner_iteratedDeriv_orthogonalKerProjection_apply_left_eq_right`),
  so the kernel component of $`\pi_n e` is determined by
  $`\langle \iota(\pi_n e), \iota(k) \rangle = \langle \iota(e), \iota(\pi_n k) \rangle` and the two
  previous identities applied to $`k`.

When $`F` is also a Hilbert space, the first two identities give the adjoints of
$`\iota \circ Q_n : F \to H` through derivatives of lower order: if $`\iota k` is the orthogonal
projection of $`h` onto $`\iota(\ker T_0)`, then for $`n \ge 1`
$`(\iota \circ Q_n)^\dagger h = -\sum_{i < n} \binom{n}{i} \left((T_{n-i} \circ Q_i)^\dagger((\iota \circ Q_0)^\dagger h) + (\iota \circ Q_i)^\dagger(\iota(\pi_{n-i} k))\right)`
({forward (full := ContinuousLinearMap.IsFredholm.adjoint_comp_iteratedDeriv_orthogonalRightInverse_apply)}`IsFredholm.adjoint_comp_iteratedDeriv_orthogonalRightInverse_apply`).

These are the identities of every order behind the first- and second-order ones of
{module}`TauCeti.Analysis.Fredholm.OrthogonalSplitting`, stated along a curve: the derivatives are
{name}`iteratedDeriv` in one real parameter. Through them, estimates on $`Q_0`, $`\pi_0` and the
derivatives of $`T` pass to the derivatives of every order of the orthogonal splitting, by induction
on the order.

## Main results

* {forward (full := ContinuousLinearMap.IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply)}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply`,
  {forward (full := ContinuousLinearMap.IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply)}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply`,
  {forward (full := ContinuousLinearMap.IsFredholm.sum_inner_iteratedDeriv_orthogonalRightInverse_orthogonalKerProjection)}`IsFredholm.sum_inner_iteratedDeriv_orthogonalRightInverse_orthogonalKerProjection`
  and
  {forward (full := ContinuousLinearMap.IsFredholm.sum_iteratedDeriv_orthogonalKerProjection_apply_apply)}`IsFredholm.sum_iteratedDeriv_orthogonalKerProjection_apply_apply`:
  the differentiated identities, as Leibniz sums.
* The component identities listed above, and
  {forward (full := ContinuousLinearMap.IsFredholm.adjoint_comp_iteratedDeriv_orthogonalRightInverse_apply)}`IsFredholm.adjoint_comp_iteratedDeriv_orthogonalRightInverse_apply`
  for the adjoints.
-/

public section

open Function Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

section IteratedDeriv

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : E →L[ℝ] H} {T : ℝ → E →L[ℝ] F} {t₀ : ℝ} {n : ℕ}

/-- *Leibniz's rule for $`T \circ Q = 1`.* Let {lean}`T` be a family of real operators, $`C^n` at
{lean}`t₀`, where {lean}`T t₀` is Fredholm and onto, and $`Q(t)` the right inverse of $`T(t)` with
values {lean}`ι`-orthogonal to its kernel. For $`n \ne 0`,
$`\sum_{i \le n} \binom{n}{i} T_{n-i}(Q_i y) = 0`, where $`T_j` and $`Q_j` are the $`j`-th
derivatives of {lean}`T` and $`Q` at {lean}`t₀`. -/
theorem IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (hn : n ≠ 0) (y : F) :
    ∑ i ∈ Finset.range (n + 1), n.choose i • iteratedDeriv (n - i) T t₀
      (iteratedDeriv i (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y) = 0 := by
  have hQ : ContDiffAt ℝ n (fun t ↦ orthogonalRightInverse ι (T t)) t₀ :=
    (hT.contDiffAt_orthogonalRightInverse (n := n) hι hsurj).comp t₀ hd
  have h := (compL ℝ F E F).flip.iteratedDeriv_of_bilinear hQ hd
  -- Near `t₀`, `T t ∘ Q t` is the identity.
  have hid : (fun t ↦ (compL ℝ F E F).flip (orthogonalRightInverse ι (T t)) (T t)) =ᶠ[𝓝 t₀]
      fun _ ↦ ContinuousLinearMap.id ℝ F := by
    filter_upwards [hd.continuousAt.eventually
        (hT.eventually_isOrthogonalKerProjection_and_isOrthogonalRightInverse hι hsurj)]
      with t ht
    ext y
    exact ht.2.rightInverse y
  simp only [hid.iteratedDeriv_eq n, iteratedDeriv_const, hn, ↓reduceIte] at h
  simpa using (DFunLike.congr_fun h y).symm

/-- *Leibniz's rule for $`T \circ \pi = 0`.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply`,
with $`\pi t` the projection onto $`\ker(T(t))` along its {lean}`ι`-orthogonal complement,
$`\sum_{i \le n} \binom{n}{i} T_{n-i}(\pi_i e) = 0` for every {lean}`n`. -/
theorem IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (e : E) :
    ∑ i ∈ Finset.range (n + 1), n.choose i • iteratedDeriv (n - i) T t₀
      (iteratedDeriv i (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e) = 0 := by
  have hπ : ContDiffAt ℝ n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ :=
    (hT.contDiffAt_orthogonalKerProjection (n := n) hι hsurj).comp t₀ hd
  have h := (compL ℝ E E F).flip.iteratedDeriv_of_bilinear hπ hd
  -- Near `t₀`, `T t ∘ π t` vanishes.
  have h0 : (fun t ↦ (compL ℝ E E F).flip (orthogonalKerProjection ι (T t)) (T t)) =ᶠ[𝓝 t₀]
      fun _ ↦ 0 := by
    filter_upwards [hd.continuousAt.eventually
        (hT.eventually_isOrthogonalKerProjection_and_isOrthogonalRightInverse hι hsurj)]
      with t ht
    ext e
    exact LinearMap.mem_ker.1 (ht.1.mem_ker e)
  simp only [h0.iteratedDeriv_eq n, iteratedDeriv_const, ite_self] at h
  simpa using (DFunLike.congr_fun h e).symm

/-- *Leibniz's rule for the orthogonality of $`Q` to the kernel.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply`,
$`\sum_{i \le n} \binom{n}{i} \langle \iota(Q_i y), \iota(\pi_{n-i} e) \rangle = 0` for every
{lean}`n`, since $`\langle \iota(Q(t)(y)), \iota(\pi(t)(e)) \rangle = 0` near {lean}`t₀`. -/
theorem IsFredholm.sum_inner_iteratedDeriv_orthogonalRightInverse_orthogonalKerProjection
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (y : F) (e : E) :
    ∑ i ∈ Finset.range (n + 1), n.choose i •
      ⟪ι (iteratedDeriv i (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y),
        ι (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e)⟫_ℝ = 0 := by
  have hQ : ContDiffAt ℝ n (fun t ↦ orthogonalRightInverse ι (T t)) t₀ :=
    (hT.contDiffAt_orthogonalRightInverse (n := n) hι hsurj).comp t₀ hd
  have hπ : ContDiffAt ℝ n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ :=
    (hT.contDiffAt_orthogonalKerProjection (n := n) hι hsurj).comp t₀ hd
  set B : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ι.comp (apply ℝ E y)) (ι.comp (apply ℝ E e))
  have h := B.iteratedDeriv_of_bilinear hQ hπ
  -- Near `t₀`, the values of `Q t` are `ι`-orthogonal to the kernel of `T t`.
  have h0 : (fun t ↦ B (orthogonalRightInverse ι (T t)) (orthogonalKerProjection ι (T t)))
      =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
    filter_upwards [hd.continuousAt.eventually
        (hT.eventually_isOrthogonalKerProjection_and_isOrthogonalRightInverse hι hsurj)]
      with t ht
    simpa [B] using ht.2.inner_eq_zero y _ (ht.1.mem_ker e)
  simp only [h0.iteratedDeriv_eq n, iteratedDeriv_const, ite_self] at h
  simpa [B] using h.symm

/-- *Leibniz's rule for $`\pi \circ \pi = \pi`.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply`,
$`\sum_{i \le n} \binom{n}{i} \pi_i(\pi_{n-i} e) = \pi_n e` for every {lean}`n`. -/
theorem IsFredholm.sum_iteratedDeriv_orthogonalKerProjection_apply_apply
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (e : E) :
    ∑ i ∈ Finset.range (n + 1), n.choose i •
      iteratedDeriv i (fun t ↦ orthogonalKerProjection ι (T t)) t₀
        (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e) =
      iteratedDeriv n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e := by
  have hπ : ContDiffAt ℝ n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ :=
    (hT.contDiffAt_orthogonalKerProjection (n := n) hι hsurj).comp t₀ hd
  have h := (compL ℝ E E E).iteratedDeriv_of_bilinear hπ hπ
  -- Near `t₀`, `π t` is idempotent.
  have hidem : (fun t ↦ compL ℝ E E E (orthogonalKerProjection ι (T t))
      (orthogonalKerProjection ι (T t))) =ᶠ[𝓝 t₀] fun t ↦ orthogonalKerProjection ι (T t) := by
    filter_upwards [hd.continuousAt.eventually
        (hT.eventually_isOrthogonalKerProjection_and_isOrthogonalRightInverse hι hsurj)]
      with t ht
    ext e
    exact ht.1.apply_of_mem_ker hι (ht.1.mem_ker e)
  rw [hidem.iteratedDeriv_eq n] at h
  simpa using (DFunLike.congr_fun h e).symm

/-- *The derivatives of the orthogonal kernel projections are symmetric:*
$`\langle \iota(\pi_n e), \iota(e') \rangle = \langle \iota(e), \iota(\pi_n e') \rangle` for every
{lean}`n`, in the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply`. -/
theorem IsFredholm.inner_iteratedDeriv_orthogonalKerProjection_apply_left_eq_right
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (e e' : E) :
    ⟪ι (iteratedDeriv n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e), ι e'⟫_ℝ =
      ⟪ι e, ι (iteratedDeriv n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e')⟫_ℝ := by
  have hπ : ContDiffAt ℝ n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ :=
    (hT.contDiffAt_orthogonalKerProjection (n := n) hι hsurj).comp t₀ hd
  set L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ (ι e')).comp (ι.comp (apply ℝ E e)) -
    (innerSL ℝ (ι e)).comp (ι.comp (apply ℝ E e'))
  -- Near `t₀`, `L (π t) = ⟪ι (π t e), ι e'⟫ - ⟪ι e, ι (π t e')⟫` vanishes.
  have h0 : (L ∘ fun t ↦ orthogonalKerProjection ι (T t)) =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
    filter_upwards [hd.continuousAt.eventually
        (hT.eventually_isOrthogonalKerProjection_and_isOrthogonalRightInverse hι hsurj)]
      with t ht
    simp only [L, Function.comp_apply, sub_apply, coe_comp, apply_apply, innerSL_apply_apply]
    rw [real_inner_comm, ht.1.inner_apply_left_eq_right e e', sub_self]
  have h := L.iteratedDeriv_comp_left hπ le_rfl
  simp only [h0.iteratedDeriv_eq n, iteratedDeriv_const, ite_self] at h
  simp only [L, sub_apply, coe_comp, Function.comp_apply, apply_apply, innerSL_apply_apply]
    at h
  rw [real_inner_comm, ← sub_eq_zero, h]

/-- *The complement component of the iterated derivatives of the right inverses.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply`, for
$`n \ne 0` the component of $`Q_n y` in the {lean}`ι`-orthogonal complement of $`\ker(T(t_0))` is

$`Q_n y - \pi_0(Q_n y) = -Q_0\left(\sum_{i < n} \binom{n}{i} T_{n-i}(Q_i y)\right)`. -/
theorem IsFredholm.sub_orthogonalKerProjection_iteratedDeriv_orthogonalRightInverse_apply
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (hn : n ≠ 0) (y : F) :
    iteratedDeriv n (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y -
        orthogonalKerProjection ι (T t₀)
          (iteratedDeriv n (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y) =
      -orthogonalRightInverse ι (T t₀) (∑ i ∈ Finset.range n, n.choose i •
        iteratedDeriv (n - i) T t₀
          (iteratedDeriv i (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y)) := by
  have h := hT.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply
    hι hsurj hd hn y
  rw [Finset.sum_range_succ_choose_nsmul, Nat.sub_self, iteratedDeriv_zero] at h
  rw [hT.sub_orthogonalKerProjection_apply hι hsurj, eq_neg_of_add_eq_zero_right h, map_neg]

/-- *The kernel pairings of the iterated derivatives of the right inverses.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply`,
for {lean}`k` in the kernel of {lean}`T t₀`,

$`\langle \iota(Q_n y), \iota(k) \rangle = -\sum_{i < n} \binom{n}{i} \langle \iota(Q_i y), \iota(\pi_{n-i} k) \rangle`.
-/
theorem IsFredholm.inner_iteratedDeriv_orthogonalRightInverse_apply (hι : Injective ι)
    (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀)) (hd : ContDiffAt ℝ n T t₀) (y : F)
    {k : E} (hk : k ∈ (T t₀).ker) :
    ⟪ι (iteratedDeriv n (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y), ι k⟫_ℝ =
      -∑ i ∈ Finset.range n, n.choose i •
        ⟪ι (iteratedDeriv i (fun t ↦ orthogonalRightInverse ι (T t)) t₀ y),
          ι (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ k)⟫_ℝ := by
  have := hT.finite_ker
  have h :=
    hT.sum_inner_iteratedDeriv_orthogonalRightInverse_orthogonalKerProjection
      hι hsurj hd y k
  rw [Finset.sum_range_succ_choose_nsmul, Nat.sub_self, iteratedDeriv_zero,
    (isOrthogonalKerProjection_orthogonalKerProjection hι (T t₀)).apply_of_mem_ker hι hk] at h
  exact eq_neg_of_add_eq_zero_right h

/-- *The complement component of the iterated derivatives of the kernel projections.* In the
setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply`,
the component of $`\pi_n e` in the {lean}`ι`-orthogonal complement of $`\ker(T(t_0))` is

$`\pi_n e - \pi_0(\pi_n e) = -Q_0\left(\sum_{i < n} \binom{n}{i} T_{n-i}(\pi_i e)\right)`. -/
theorem IsFredholm.sub_orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_apply
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (e : E) :
    iteratedDeriv n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e -
        orthogonalKerProjection ι (T t₀)
          (iteratedDeriv n (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e) =
      -orthogonalRightInverse ι (T t₀) (∑ i ∈ Finset.range n, n.choose i •
        iteratedDeriv (n - i) T t₀
          (iteratedDeriv i (fun t ↦ orthogonalKerProjection ι (T t)) t₀ e)) := by
  have h := hT.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply
    hι hsurj hd e
  rw [Finset.sum_range_succ_choose_nsmul, Nat.sub_self, iteratedDeriv_zero] at h
  rw [hT.sub_orthogonalKerProjection_apply hι hsurj, eq_neg_of_add_eq_zero_right h, map_neg]

/-- *The kernel component of the iterated derivatives of the kernel projections on the
kernel.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply`,
for {lean}`k` in the kernel of {lean}`T t₀`,

$`\pi_0(\pi_{m+1} k) = -\sum_{i < m} \binom{m+1}{i+1} \pi_{i+1}(\pi_{m-i} k)`.

In particular $`\pi_0 (\pi' k) = 0`. -/
theorem IsFredholm.orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_of_mem_ker
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀)) {m : ℕ}
    (hd : ContDiffAt ℝ (m + 1) T t₀) {k : E} (hk : k ∈ (T t₀).ker) :
    orthogonalKerProjection ι (T t₀)
        (iteratedDeriv (m + 1) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ k) =
      -∑ i ∈ Finset.range m, (m + 1).choose (i + 1) •
        iteratedDeriv (i + 1) (fun t ↦ orthogonalKerProjection ι (T t)) t₀
          (iteratedDeriv (m - i) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ k) := by
  have := hT.finite_ker
  have h :=
    hT.sum_iteratedDeriv_orthogonalKerProjection_apply_apply
      hι hsurj hd k
  -- The top term `π_(m+1) (π₀ k) = π_(m+1) k` cancels the right side, and the bottom term is
  -- `π₀ (π_(m+1) k)`.
  rw [Finset.sum_range_succ_choose_nsmul, Nat.sub_self, iteratedDeriv_zero,
    (isOrthogonalKerProjection_orthogonalKerProjection hι (T t₀)).apply_of_mem_ker hι hk,
    add_eq_right, Finset.sum_range_succ', Nat.choose_zero_right, one_smul, Nat.sub_zero,
    iteratedDeriv_zero] at h
  have hs : ∑ i ∈ Finset.range m, (m + 1).choose (i + 1) •
      iteratedDeriv (i + 1) (fun t ↦ orthogonalKerProjection ι (T t)) t₀
        (iteratedDeriv (m + 1 - (i + 1)) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ k) =
      ∑ i ∈ Finset.range m, (m + 1).choose (i + 1) •
        iteratedDeriv (i + 1) (fun t ↦ orthogonalKerProjection ι (T t)) t₀
          (iteratedDeriv (m - i) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ k) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_add_right]
  rw [hs] at h
  exact eq_neg_of_add_eq_zero_right h

end IteratedDeriv

section Adjoint

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : E →L[ℝ] H} {T : ℝ → E →L[ℝ] F} {t₀ : ℝ} {n : ℕ}

/-- *The adjoints of the iterated derivatives of the right inverses.* In the setting of
{name}`IsFredholm.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply`, let {lean}`F`
also be a Hilbert space, and let {lean}`k` be in the kernel of {lean}`T t₀` with {lean}`h - ι k`
{lean}`ι`-orthogonal to that kernel, so that {lean}`ι k` is the orthogonal projection of {lean}`h`
onto the closed subspace $`\iota(\ker T_0)`. Then, for $`n \ne 0`, the adjoints of
$`\iota \circ Q_i : F \to H` satisfy

$`(\iota \circ Q_n)^\dagger h = -\sum_{i < n} \binom{n}{i} \left((T_{n-i} \circ Q_i)^\dagger((\iota \circ Q_0)^\dagger h) + (\iota \circ Q_i)^\dagger(\iota(\pi_{n-i} k))\right)`.

Indeed $`(\iota \circ Q_0)^\dagger` vanishes on {lean}`ι k`, and pairing with $`f` splits
$`\langle h, \iota(Q_n f) \rangle` into the complement component of $`Q_n f`, paired with
{lean}`h - ι k`, and its kernel component, paired with {lean}`ι k`. For $`n = 1` and $`k = 0` this
is {name}`IsFredholm.adjoint_comp_fderiv_orthogonalRightInverse_apply` along a curve. -/
theorem IsFredholm.adjoint_comp_iteratedDeriv_orthogonalRightInverse_apply
    (hι : Injective ι) (hT : IsFredholm (T t₀)) (hsurj : Surjective (T t₀))
    (hd : ContDiffAt ℝ n T t₀) (hn : n ≠ 0) {k : E} (hk : k ∈ (T t₀).ker) {h : H}
    (horth : ∀ e ∈ (T t₀).ker, ⟪h - ι k, ι e⟫_ℝ = 0) :
    adjoint (ι ∘L iteratedDeriv n (fun t ↦ orthogonalRightInverse ι (T t)) t₀) h =
      -∑ i ∈ Finset.range n, n.choose i •
        (adjoint (iteratedDeriv (n - i) T t₀ ∘L
            iteratedDeriv i (fun t ↦ orthogonalRightInverse ι (T t)) t₀)
          (adjoint (ι ∘L orthogonalRightInverse ι (T t₀)) h) +
        adjoint (ι ∘L iteratedDeriv i (fun t ↦ orthogonalRightInverse ι (T t)) t₀)
          (ι (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection ι (T t)) t₀ k))) := by
  have := hT.finite_ker
  have hQ := hT.isOrthogonalRightInverse_orthogonalRightInverse hι hsurj
  have hπ := isOrthogonalKerProjection_orthogonalKerProjection hι (T t₀)
  -- `ι k` is orthogonal to the range of `ι ∘ Q₀`.
  have hA (y : F) : ⟪ι k, ι (orthogonalRightInverse ι (T t₀) y)⟫_ℝ = 0 := by
    rw [real_inner_comm, hQ.inner_eq_zero y k hk]
  refine ext_inner_right ℝ fun f ↦ ?_
  -- `ι (Qₙ f) = -ι (Q₀ (∑_{i<n} C(n,i) T_(n-i) (Qᵢ f))) + ι (π₀ (Qₙ f))`.
  have hsplit := congrArg ι
    (hT.sub_orthogonalKerProjection_iteratedDeriv_orthogonalRightInverse_apply hι hsurj hd hn f)
  rw [map_sub, map_neg, sub_eq_iff_eq_add] at hsplit
  have h2 := horth _ (hπ.mem_ker (iteratedDeriv n (fun t ↦ orthogonalRightInverse ι (T t)) t₀ f))
  have hh : ∀ v : H, ⟪h, v⟫_ℝ = ⟪h - ι k, v⟫_ℝ + ⟪v, ι k⟫_ℝ := fun v ↦ by
    rw [real_inner_comm (ι k) v, ← inner_add_left, sub_add_cancel]
  -- Pair the complement component with `h - ι k` and the kernel component with `ι k`.
  rw [adjoint_inner_left, comp_apply, hh,
    hT.inner_iteratedDeriv_orthogonalRightInverse_apply hι hsurj hd f hk, hsplit, inner_add_right,
    h2, add_zero, inner_neg_right, inner_sub_left, hA, sub_zero]
  simp only [inner_neg_left, inner_sum, sum_inner, map_sum, ← Nat.cast_smul_eq_nsmul ℝ,
    real_inner_smul_left, real_inner_smul_right, map_smul, adjoint_inner_left, comp_apply,
    inner_add_left, smul_eq_mul, mul_add, Finset.sum_add_distrib, neg_add, add_right_inj, neg_inj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

end Adjoint

end ContinuousLinearMap
