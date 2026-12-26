/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Nilpotent
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The decomposition of the Serre half algebra along a simple generator

Let $`H = K\langle\theta_i\rangle / I_S` be the Serre half algebra of a Cartan datum
({name}`TauCeti.HalfSerre`), with $`\chi = \operatorname{cartanBraiding}(D, q)`, right skew
derivatives $`R_i` and diagonal scalings $`\sigma_i : \theta_j \mapsto \chi i j \theta_j`. Fix a
simple root $`i` and let $`C_i = \ker R_i`. This file proves

  $`H = \bigoplus_{n \ge 0} C_i \theta_i^n`,

the first step of the proof of the Serre presentation theorem.

The braided adjoint action $`ad \theta_i (x) = \theta_i x - \sigma_i(x) \theta_i`, which on a
homogeneous $`x` of degree $`\beta` is $`\theta_i x - \chi(\alpha_i, \beta) x \theta_i`, is a skew
derivation for $`\sigma_i` and preserves $`C_i`. Since
$`\theta_i c = ad \theta_i (c) + \sigma_i(c) \theta_i`, the span of the $`C_i \theta_i^n` is a left
ideal containing $`1`, hence all of $`H`. For directness,
$`R_i (c \theta_i^{n+1}) = (n + 1)_t c \theta_i^n` for $`c \in C_i`, with $`t = \chi i i` and
$`(n + 1)_t = 1 + t + \cdots + t^n`; applying $`R_i` to a vanishing sum and inducting on its length
shows that every coefficient vanishes, provided these geometric sums are nonzero.

## Main definitions

* {forward}`TauCeti.halfSerreAd` applied to $`D`, $`q`, $`i`: the braided adjoint action
  $`x \mapsto \theta_i x - \sigma_i(x) \theta_i` of $`\theta_i` on $`H`, a skew derivation for
  $`\sigma_i`.
* {forward}`TauCeti.halfSerreDecomposition`: the linear equivalence
  $`(\mathbb{N} \to_0 C_i) \simeq H`, $`c \mapsto \sum_n c_n \theta_i^n`.

## Main results

* {forward}`TauCeti.halfSerreAd_iterate_mul_eq_zero`: if $`(ad \theta_i)^a` kills $`\sigma_i^k x`
  and $`(ad \theta_i)^b` kills $`\sigma_i^k y` for every $`k`, then $`(ad \theta_i)^{a + b}` kills
  $`x y`.
* {forward}`TauCeti.halfSerreRemoveRight_halfSerreAd_eq_zero`: $`ad \theta_i` preserves
  $`C_i = \ker R_i`.
* {forward}`TauCeti.halfSerreRemoveRight_mul_generator_pow_succ`:
  $`R_i (c \theta_i^{n+1}) = (n + 1)_t c \theta_i^n` on $`C_i`.
* {forward}`TauCeti.exists_eq_sum_mul_halfSerreGenerator_pow_of_submodule`: for any subspace $`C`
  containing $`1` and stable under left multiplication by the $`\theta_j`, $`j \ne i`, under
  $`ad \theta_i` and under $`\sigma_i`, every element of $`H` is a sum $`\sum_n c_n \theta_i^n` with
  $`c_n \in C`.
* {forward}`TauCeti.exists_eq_sum_mul_halfSerreGenerator_pow`: the case $`C = \ker R_i`.
* {forward}`TauCeti.eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero`: such a sum vanishes only if
  every $`c_n` does.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemmas 4.30 and 4.31.
* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §38.1.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Finset QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

/-! ### The braided adjoint action of a simple generator -/

/-- The braided adjoint action of the simple generator $`\theta_i` on the Serre half algebra,
$`ad \theta_i (x) = \theta_i x - \sigma_i(x) \theta_i`, where $`\sigma_i` is the diagonal scaling
$`\theta_j \mapsto \chi i j \theta_j`. On a homogeneous $`x` of degree $`\beta` it is the braided
commutator $`\theta_i x - \chi(\alpha_i, \beta) x \theta_i`. It is a skew derivation for
$`\sigma_i`: $`ad \theta_i (x y) = \sigma_i(x) \, ad \theta_i (y) + ad \theta_i (x) \, y`. -/
def halfSerreAd (i : I) : SigmaDerivation (halfSerreScale D q (cartanBraiding D q i)) where
  toLinearMap := LinearMap.mulLeft K (halfSerreGenerator D q i) -
    LinearMap.mulRight K (halfSerreGenerator D q i) ∘ₗ
      (halfSerreScale D q (cartanBraiding D q i)).toLinearMap
  leibniz' x y := by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  map_one' := by simp

theorem halfSerreAd_apply (i : I) (x : HalfSerre D q) :
    halfSerreAd D q i x = halfSerreGenerator D q i * x -
      halfSerreScale D q (cartanBraiding D q i) x * halfSerreGenerator D q i := by rfl

/-- The braided adjoint action on a generator:
$`ad \theta_i (\theta_j) = \theta_i \theta_j - \chi i j \theta_j \theta_i`. -/
@[simp]
theorem halfSerreAd_generator (i j : I) :
    halfSerreAd D q i (halfSerreGenerator D q j) = halfSerreGenerator D q i *
      halfSerreGenerator D q j - cartanBraiding D q i j •
        (halfSerreGenerator D q j * halfSerreGenerator D q i) := by
  rw [halfSerreAd_apply, halfSerreScale_generator, smul_mul_assoc]

/-- Left multiplication by $`\theta_i` moves past {lean}`x` as
$`\theta_i x = ad \theta_i (x) + \sigma_i(x) \theta_i`. -/
theorem halfSerreGenerator_mul_eq_halfSerreAd_add (i : I) (x : HalfSerre D q) :
    halfSerreGenerator D q i * x = halfSerreAd D q i x +
      halfSerreScale D q (cartanBraiding D q i) x * halfSerreGenerator D q i := by
  rw [halfSerreAd_apply, sub_add_cancel]

variable {D q}

/-- A diagonal scaling $`\sigma_c` commutes with the braided adjoint action of $`\theta_i` up to
$`c_i`: $`\sigma_c(ad \theta_i x) = c_i \, ad \theta_i (\sigma_c x)`. -/
theorem halfSerreScale_halfSerreAd (c : I → K) (i : I) (x : HalfSerre D q) :
    halfSerreScale D q c (halfSerreAd D q i x) =
      c i • halfSerreAd D q i (halfSerreScale D q c x) := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  simp only [halfSerreAd_apply, map_sub, map_mul, halfSerreScale_generator, smul_sub,
    halfSerreScale_halfSerreMk, diagScale_diagScale, mul_comm (cartanBraiding D q i) c,
    smul_mul_assoc, mul_smul_comm]

/-- If $`\sigma_i x = s x`, then $`\sigma_i(ad \theta_i x) = \chi i i \, s \, (ad \theta_i x)`. -/
theorem halfSerreScale_halfSerreAd_of_eq_smul (i : I) {s : K} {x : HalfSerre D q}
    (hx : halfSerreScale D q (cartanBraiding D q i) x = s • x) :
    halfSerreScale D q (cartanBraiding D q i) (halfSerreAd D q i x) =
      (cartanBraiding D q i i * s) • halfSerreAd D q i x := by
  rw [halfSerreScale_halfSerreAd, hx, map_smul, smul_smul]

/-- If $`\sigma_i x = s x`, then $`\sigma_i(e_i^n x) = \chi_{ii}^n \, s \, (e_i^n x)` for
$`e_i = ad \theta_i`. -/
theorem halfSerreScale_halfSerreAd_iterate_of_eq_smul (i : I) {s : K} {x : HalfSerre D q}
    (hx : halfSerreScale D q (cartanBraiding D q i) x = s • x) (n : ℕ) :
    halfSerreScale D q (cartanBraiding D q i) ((halfSerreAd D q i)^[n] x) =
      (cartanBraiding D q i i ^ n * s) • (halfSerreAd D q i)^[n] x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', halfSerreScale_halfSerreAd_of_eq_smul i ih, ← mul_assoc,
      ← pow_succ']

/-- *Products of $`ad \theta_i`-nilpotent elements are $`ad \theta_i`-nilpotent.* If
$`(ad \theta_i)^a` kills every $`\sigma_i^k x` and $`(ad \theta_i)^b` kills every $`\sigma_i^k y`,
then $`(ad \theta_i)^{a + b}` kills $`x y`. This follows from the skew Leibniz rule
$`ad \theta_i (x y) = \sigma_i(x) \, ad \theta_i (y) + ad \theta_i (x) \, y` and from
$`\sigma_i(ad \theta_i x) = \chi_{ii} \, ad \theta_i (\sigma_i x)`
({name}`TauCeti.SigmaDerivation.iterate_mul_eq_zero`); it is the step of the local nilpotence of
$`ad \theta_i` that does not use the Serre relations. -/
theorem halfSerreAd_iterate_mul_eq_zero (i : I) {a b : ℕ} {x y : HalfSerre D q}
    (hx : ∀ k, (halfSerreAd D q i)^[a] ((halfSerreScale D q (cartanBraiding D q i))^[k] x) = 0)
    (hy : ∀ k, (halfSerreAd D q i)^[b] ((halfSerreScale D q (cartanBraiding D q i))^[k] y) = 0) :
    (halfSerreAd D q i)^[a + b] (x * y) = 0 :=
  (halfSerreAd D q i).iterate_mul_eq_zero (halfSerreScale_halfSerreAd _ i) hx hy

/-! ### Spanning -/

section Spanning

variable {i : I} (C : Submodule K (HalfSerre D q))

variable (i) in
/-- The map $`c \mapsto \sum_n c_n \theta_i^n` from finitely supported sequences in a subspace
{lean}`C`. -/
private def mulPowSum : (ℕ →₀ C) →ₗ[K] HalfSerre D q :=
  Finsupp.lsum K fun n => LinearMap.mulRight K (halfSerreGenerator D q i ^ n) ∘ₗ C.subtype

private theorem mulPowSum_apply (c : ℕ →₀ C) :
    mulPowSum i C c = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  rw [mulPowSum, Finsupp.lsum_apply]
  -- Each summand is right multiplication by `θᵢⁿ` composed with the inclusion of `C`.
  exact Finsupp.sum_congr fun n _ => rfl

private theorem mulPowSum_single (n : ℕ) (c : C) :
    mulPowSum i C (Finsupp.single n c) = (c : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  rw [mulPowSum_apply, Finsupp.sum_single_index (by simp)]

variable (hθ : ∀ j, j ≠ i → ∀ c ∈ C, halfSerreGenerator D q j * c ∈ C)
  (had : ∀ c ∈ C, halfSerreAd D q i c ∈ C)
  (hσ : ∀ c ∈ C, halfSerreScale D q (cartanBraiding D q i) c ∈ C)
include hθ had hσ

/-- Left multiplication by a generator preserves the span of the $`c \theta_i^n`, $`c \in C`. -/
private theorem generator_mul_mem_range_mulPowSum (j : I) {y : HalfSerre D q}
    (hy : y ∈ LinearMap.range (mulPowSum i C)) :
    halfSerreGenerator D q j * y ∈ LinearMap.range (mulPowSum i C) := by
  obtain ⟨f, rfl⟩ := hy
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, mul_add]; exact add_mem hf hg
  | single n c =>
    rw [mulPowSum_single]
    by_cases hij : j = i
    · subst hij
      rw [← mul_assoc, halfSerreGenerator_mul_eq_halfSerreAd_add, add_mul, mul_assoc, ← pow_succ']
      exact add_mem ⟨Finsupp.single n ⟨_, had c c.property⟩, mulPowSum_single C n _⟩
        ⟨Finsupp.single (n + 1) ⟨_, hσ c c.property⟩, mulPowSum_single C (n + 1) _⟩
    · rw [← mul_assoc]
      exact ⟨Finsupp.single n ⟨_, hθ j hij c c.property⟩, mulPowSum_single C n _⟩

/-- *The $`c \theta_i^n`, $`c \in C`, span the Serre half algebra* for any subspace {lean}`C`
containing $`1` and stable under left multiplication by the $`\theta_j`, $`j \ne i`, under
$`ad \theta_i` and under $`\sigma_i`: every element is a finite sum $`\sum_n c_n \theta_i^n` with
each $`c_n \in C`. -/
theorem exists_eq_sum_mul_halfSerreGenerator_pow_of_submodule (h1 : (1 : HalfSerre D q) ∈ C)
    (y : HalfSerre D q) :
    ∃ c : ℕ →₀ C, y = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n := by
  suffices h : ∀ x : FreeAlgebra K I, ∀ v ∈ LinearMap.range (mulPowSum i C),
      halfSerreMk D q x * v ∈ LinearMap.range (mulPowSum i C) by
    obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q y
    obtain ⟨c, hc⟩ := by
      simpa using h x 1 ⟨Finsupp.single 0 ⟨1, h1⟩, by rw [mulPowSum_single]; simp⟩
    exact ⟨c, by rw [← hc, mulPowSum_apply]⟩
  intro x
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro v hv; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r hv
  | grade1 j => intro v hv; simpa using generator_mul_mem_range_mulPowSum C hθ had hσ j hv
  | mul x y hx hy => intro v hv; rw [map_mul, mul_assoc]; exact hx _ (hy v hv)
  | add x y hx hy => intro v hv; rw [map_add, add_mul]; exact add_mem (hx v hv) (hy v hv)

end Spanning

variable [DecidableEq I]
variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-! ### The kernel of a right skew derivative -/

/-- *The braided adjoint action of $`\theta_i` preserves the kernel of $`R_i`.* -/
theorem halfSerreRemoveRight_halfSerreAd_eq_zero {i : I} {x : HalfSerre D q}
    (hx : halfSerreRemoveRight D q hfac i x = 0) :
    halfSerreRemoveRight D q hfac i (halfSerreAd D q i x) = 0 := by
  rw [halfSerreAd_apply, map_sub, halfSerreRemoveRight_mul, halfSerreRemoveRight_mul, hx,
    halfSerreRemoveRight_halfSerreScale, hx]
  simp

/-- On the kernel of $`R_i`, $`R_i(c \theta_i^{n+1}) = (1 + t + \cdots + t^n) c \theta_i^n` with
$`t = \chi i i`. -/
theorem halfSerreRemoveRight_mul_generator_pow_succ {i : I} {c : HalfSerre D q}
    (hc : halfSerreRemoveRight D q hfac i c = 0) (n : ℕ) :
    halfSerreRemoveRight D q hfac i (c * halfSerreGenerator D q i ^ (n + 1)) =
      (∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m) • (c * halfSerreGenerator D q i ^ n) := by
  induction n with
  | zero => simp [halfSerreRemoveRight_mul, hc]
  | succ n ih =>
    rw [pow_succ _ (n + 1), ← mul_assoc, halfSerreRemoveRight_mul, ih, geom_sum_succ (n := n + 1)]
    simp only [halfSerreRemoveRight_generator, ↓reduceIte, halfSerreScale_generator,
      smul_mul_smul_comm, mul_one, mul_assoc, ← pow_succ]
    module

/-- *The $`c \theta_i^n` span the Serre half algebra*: every element is a finite sum
$`\sum_n c_n \theta_i^n` with each $`c_n` in the kernel of $`R_i`. -/
theorem exists_eq_sum_mul_halfSerreGenerator_pow (i : I) (y : HalfSerre D q) :
    ∃ c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i),
      y = c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n :=
  exists_eq_sum_mul_halfSerreGenerator_pow_of_submodule (i := i) _
    (fun _ hj _ hc => halfSerreRemoveRight_mul_eq_zero hfac
      (halfSerreRemoveRight_generator_of_ne hfac (Ne.symm hj)) hc)
    (fun _ hc => halfSerreRemoveRight_halfSerreAd_eq_zero hfac hc)
    (fun _ hc => halfSerreRemoveRight_halfSerreScale_eq_zero hfac _ hc)
    (halfSerreRemoveRight_one hfac i) y

/-! ### Directness -/

/-- A vanishing finite sum $`\sum_{n < N} c_n \theta_i^n` with each $`c_n` in the kernel of $`R_i`
has all coefficients zero, when the geometric sums $`1 + t + \cdots + t^n`, $`t = \chi i i`, are
nonzero. -/
private theorem eq_zero_of_sum_range_eq_zero {i : I}
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) (N : ℕ) :
    ∀ c : ℕ → HalfSerre D q, (∀ n, halfSerreRemoveRight D q hfac i (c n) = 0) →
      ∑ n ∈ range N, c n * halfSerreGenerator D q i ^ n = 0 → ∀ n < N, c n = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro c hc hsum
    have hR := congrArg (halfSerreRemoveRight D q hfac i) hsum
    rw [map_sum, sum_range_succ', pow_zero, mul_one, hc 0, add_zero, map_zero] at hR
    simp only [halfSerreRemoveRight_mul_generator_pow_succ hfac (hc _)] at hR
    have hsucc := ih (fun n => (∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m) • c (n + 1))
      (fun n => by rw [map_smul, hc, smul_zero]) (by simpa only [smul_mul_assoc] using hR)
    have hsucc' : ∀ n < N, c (n + 1) = 0 := fun n hn =>
      (smul_eq_zero.mp (hsucc n hn)).resolve_left (hgeom n)
    have h0 : c 0 = 0 := by
      rw [sum_range_succ', pow_zero, mul_one,
        sum_eq_zero fun n hn => by rw [hsucc' n (mem_range.mp hn), zero_mul], zero_add] at hsum
      exact hsum
    rintro (_ | n) hn
    · exact h0
    · exact hsucc' n (by omega)

/-- *The sum $`\sum_n C_i \theta_i^n` is direct.* If $`\sum_n c_n \theta_i^n = 0` with each $`c_n`
in the kernel of $`R_i`, then every $`c_n` vanishes, provided the geometric sums
$`1 + t + \cdots + t^n`, $`t = \chi i i = q_i^2`, are nonzero (for instance when no $`q_i` is a root
of unity). -/
theorem eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero {i : I}
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0)
    {c : ℕ →₀ HalfSerre D q} (hc : ∀ n, halfSerreRemoveRight D q hfac i (c n) = 0)
    (hsum : (c.sum fun n x => x * halfSerreGenerator D q i ^ n) = 0) : c = 0 := by
  obtain ⟨N, hN⟩ := c.support.exists_nat_subset_range
  rw [Finsupp.sum_of_support_subset c hN _ (by simp)] at hsum
  ext n
  by_cases hn : n < N
  · exact eq_zero_of_sum_range_eq_zero hfac hgeom N c hc hsum n hn
  · exact Finsupp.notMem_support_iff.mp fun h => hn (mem_range.mp (hN h))

/-! ### The decomposition -/

variable (D q) in
/-- *The decomposition $`H = \bigoplus_n C_i \theta_i^n`* of the Serre half algebra along a simple
generator, with $`C_i = \ker R_i`: the linear equivalence $`c \mapsto \sum_n c_n \theta_i^n`. It
needs the geometric sums $`1 + t + \cdots + t^n`, $`t = \chi i i = q_i^2`, to be nonzero. -/
def halfSerreDecomposition (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) :
    (ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) ≃ₗ[K] HalfSerre D q :=
  LinearEquiv.ofBijective (mulPowSum i (LinearMap.ker (halfSerreRemoveRight D q hfac i)))
    ⟨by
      refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
      have h := eq_zero_of_sum_mul_halfSerreGenerator_pow_eq_zero hfac hgeom
        (c := c.mapRange Subtype.val rfl) (fun n => by simp)
        (by rwa [Finsupp.sum_mapRange_index (by simp), ← mulPowSum_apply])
      ext n
      simpa using DFunLike.congr_fun h n,
    fun y => by
      obtain ⟨c, rfl⟩ := exists_eq_sum_mul_halfSerreGenerator_pow hfac i y
      exact ⟨c, (mulPowSum_apply _ c).symm⟩⟩

/-- The decomposition sends {lean}`c` to $`\sum_n c_n \theta_i^n`. -/
@[simp]
theorem halfSerreDecomposition_apply (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0)
    (c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) :
    halfSerreDecomposition D q hfac i hgeom c =
      c.sum fun n x => (x : HalfSerre D q) * halfSerreGenerator D q i ^ n :=
  mulPowSum_apply _ c

/-- The inverse of the decomposition reads off the single component of $`c \theta_i^n`,
$`c \in \ker R_i`. -/
@[simp]
theorem halfSerreDecomposition_symm_mul_halfSerreGenerator_pow (i : I)
    (hgeom : ∀ n, ∑ m ∈ range (n + 1), cartanBraiding D q i i ^ m ≠ 0) {c : HalfSerre D q}
    (hc : c ∈ LinearMap.ker (halfSerreRemoveRight D q hfac i)) (n : ℕ) :
    (halfSerreDecomposition D q hfac i hgeom).symm (c * halfSerreGenerator D q i ^ n) =
      Finsupp.single n ⟨c, hc⟩ := by
  rw [LinearEquiv.symm_apply_eq, halfSerreDecomposition_apply, Finsupp.sum_single_index (by simp)]

end TauCeti
