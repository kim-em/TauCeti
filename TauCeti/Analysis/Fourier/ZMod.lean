/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Count
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete Fourier transform on {forward_lean}`ZMod N`: Parseval, convolution, bounds and
reductions

The unnormalized transform $`\mathcal{F} \Phi(k) = \sum_j e(-j k / N) \Phi(j)` satisfies Parseval's
identity
$`\sum_k \langle \mathcal{F} \Phi(k), \mathcal{F} \Psi(k) \rangle = N \sum_j \langle \Phi(j), \Psi(j) \rangle`,
the factor $`N` reflecting the normalization, and it turns the cyclic convolution
$`(\Phi \star \Psi)(x) = \sum_a \Phi(a) \Psi(x - a)` into the pointwise product. These are the basic
identities of discrete Fourier analysis on the cyclic group. They are stated for Mathlib's
{name}`ZMod.dft` and Mathlib's discrete convolution, with vector values. For scalar values, the
finite Fourier transform on the dual of a module,
{name (scope := "TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual")}`AddChar.fourierTransform`, has
its own convolution identity
{name (scope := "TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual")}`AddChar.fourierTransform_convolution`,
and
{name (scope := "TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual")}`AddChar.fourierTransform_stdAddChar_mul`
compares it with {name}`ZMod.dft` up to $`k \mapsto -k`.

For $`v \mid N`, a function $`f` on {forward_lean}`ZMod v` pulls back to {forward_lean}`ZMod N`
along the reduction {forward_lean (ns := ZMod)}`fun j : ZMod N ↦ (j.val : ZMod v)`. Its discrete
Fourier transform modulo $`N` is supported on the multiples of $`L = N / v`, where it is $`L` times
the transform of $`f` modulo $`v`:
$`\mathcal{F}(f \circ \operatorname{reduction})(L m) = L \cdot \mathcal{F} f(m)`. At the multiples
of $`L` the additive characters modulo $`N` are those modulo $`v`, and every fibre of the reduction
has $`L` elements. Off the multiples of $`L`, translating by $`v`, which fixes the reduction,
multiplies the transform by a nontrivial root of unity, so the transform vanishes.

This is how the Fourier coefficients of a Dirichlet character modulo $`v` appear in sums over the
residues modulo a multiple $`N` of $`v`.

The values of the standard additive character are $`N`-th roots of unity, so the transform of a
function with values in a subring $`R \subseteq \mathbb{C}` containing them again has its values in
$`R`.

## Main results

* {forward}`ZMod.dft_comp_linearMap`: applying a complex-linear map to a signal commutes with its
  DFT.
* {forward}`ZMod.sum_inner_dft_dft`: *Parseval's identity*
  $`\sum_k \langle \mathcal{F} \Phi(k), \mathcal{F} \Psi(k) \rangle = N \sum_j \langle \Phi(j), \Psi(j) \rangle`
  for functions with values in a complex inner product space, and {forward}`ZMod.sum_norm_sq_dft`,
  its form $`\sum_k \|\mathcal{F} \Phi(k)\|^2 = N \sum_j \|\Phi(j)\|^2`.
* {forward}`ZMod.dft_addConvolution`: *the cyclic convolution theorem* for the discrete convolution
  through a bilinear map $`L`,
  $`\mathcal{F}(\Phi \star_{+}[L] \Psi)(k) = L(\mathcal{F} \Phi(k), \mathcal{F} \Psi(k))`, and
  {forward}`ZMod.dft_addRingConvolution`, its form
  $`\mathcal{F}(\Phi \star_{r+} \Psi) = \mathcal{F} \Phi \cdot \mathcal{F} \Psi` for functions with
  values in a $`\mathbb{C}`-algebra, such as $`\mathbb{C}` itself.
* {forward}`DirichletCharacter.IsPrimitive.invDFT_apply` evaluates the normalized inverse transform
  by Mathlib’s primitive Gauss-sum formula.
* {forward}`ZMod.norm_invDFT_le_of_forall_norm_le`: a pointwise bound on a function also bounds
  every coefficient of its inverse Fourier transform.
* {forward}`ZMod.fourier_val_div_eq_stdAddChar`: the Fourier mode $`n` at
  $`\operatorname{val}(j) / N` on the circle is the standard additive character at $`j \cdot n`, and
  {forward}`ZMod.val_div_natCast_mem_Icc`: $`\operatorname{val}(j) / N` lies in $`[0, 1]`.
* {forward}`ZMod.stdAddChar_mul_intCast`: the same identity read from the character,
  $`\operatorname{stdAddChar}(j \cdot n) = e(n \cdot (\operatorname{val}(j) / N))` with
  {forward_lean}`e = Real.fourierChar`.
* {forward}`ZMod.fourier_mul_val_div_eq_stdAddChar`: the same identity on
  {forward_lean (ns := ZMod)}`AddCircle (T : ℝ)` at the node $`T \cdot \operatorname{val}(j) / N`.
* {forward}`ZMod.sum_inv_mul_stdAddChar_mul`: the averaged orthogonality of the characters, which
  keeps exactly the terms with $`l \equiv k(\operatorname{mod}(N))`.
* {forward}`ZMod.dft_comp_natCast_val`: the transform of a function of the reduction modulo
  $`v \mid N`.
* {forward}`ZMod.dft_apply_mem`: the transform of an $`R`-valued function is $`R`-valued when $`R`
  contains the $`N`-th roots of unity.
* {forward}`ZMod.map_dft_of_comp_unitMul`: a cyclotomic coefficient map $`\sigma` sends
  $`\mathcal{F} \Phi k` to $`\mathcal{F} \Psi k` when $`\Psi(d \cdot j) = \sigma(\Phi(j))`.
* {forward}`ZMod.sum_stdAddChar_symplectic_mul`: the symplectic characters
  $`x \mapsto \operatorname{stdAddChar}(a_1 x_0 - a_0 x_1)` of $`\operatorname{ZMod}(N)^2` are
  orthogonal, and {forward}`ZMod.sum_stdAddChar_symplectic`: each sums to zero unless $`a = 0`.
* {forward}`ZMod.dft_stdAddChar_mul`: the transform of the character
  $`j \mapsto \operatorname{stdAddChar}(b \cdot j)` is $`N` times the indicator function of $`b`.
* {forward}`ZMod.dft_const`: the transform of a constant function $`c` is $`N c` times the indicator
  function of $`0`.

## References

* M. Vetterli, J. Kovačević, V. K. Goyal, _Foundations of Signal Processing_, Cambridge
  University Press, 2014: equation (3.171), p. 257, the circular convolution property, and
  equation (3.179), p. 258, Parseval's equality.
-/

public section

open scoped InnerProductSpace DiscreteConvolution

namespace ZMod

/-- Applying a complex-linear map to the values of a signal commutes with the discrete Fourier
transform. -/
theorem dft_comp_linearMap {N : ℕ} [NeZero N] {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (φ : E →ₗ[ℂ] F) (f : ZMod N → E) : 𝓕 (φ ∘ f) = φ ∘ 𝓕 f := by
  funext k
  simp only [dft_apply, Function.comp_apply, map_sum, LinearMap.map_smul]

/-- The normalized inverse discrete Fourier transform preserves uniform norm bounds. -/
theorem norm_invDFT_le_of_forall_norm_le {N : ℕ} [NeZero N] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {Φ : ZMod N → E} {C : ℝ}
    (hΦ : ∀ a, ‖Φ a‖ ≤ C) (k : ZMod N) : ‖𝓕⁻ Φ k‖ ≤ C := by
  rw [invDFT_apply]
  simp only [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ a : ZMod N, ‖Φ a‖ := by
      gcongr
      simpa [norm_smul, AddChar.norm_apply] using
        norm_sum_le Finset.univ (fun a : ZMod N ↦ stdAddChar (a * k) • Φ a)
    _ ≤ (N : ℝ)⁻¹ * ∑ _a : ZMod N, C := by gcongr; exact hΦ _
    _ = C := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne N]

variable {v N : ℕ} [NeZero v] [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The Fourier mode {lean}`n` at the residue representative {lean}`j.val / N` of the circle is the
standard additive character at $`j \cdot n`. -/
theorem fourier_val_div_eq_stdAddChar (j : ZMod N) (n : ℤ) :
    AddCircle.fourier n ((j.val / (N : ℝ) : ℝ) : UnitAddCircle) =
      stdAddChar (j * (n : ZMod N)) := by
  rw [AddCircle.fourier_coe_apply, stdAddChar_apply]
  have h := toCircle_intCast (N := N) (n * j.val)
  rw [Int.cast_mul, Int.cast_natCast, natCast_zmod_val, mul_comm] at h
  rw [h]
  push_cast
  congr 1
  ring

/-- *Integer phase of the standard additive character.* For {lean}`j : ZMod N` and an integer
{lean}`n`, $`\operatorname{stdAddChar}(j \cdot n) = e(n \cdot (\operatorname{val}(j) / N))`, where
$`e(t) = \exp(2 \pi i t)` is {name}`Real.fourierChar`. This is {name}`fourier_val_div_eq_stdAddChar`
with the Fourier mode written as a value of {name}`Real.fourierChar`. -/
theorem stdAddChar_mul_intCast (j : ZMod N) (n : ℤ) :
    stdAddChar (j * (n : ZMod N)) = (Real.fourierChar ((n : ℝ) * ((j.val : ℝ) / N)) : ℂ) := by
  rw [← fourier_val_div_eq_stdAddChar, AddCircle.fourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- The residue representative {lean}`j.val / N` lies in the unit interval. -/
theorem val_div_natCast_mem_Icc (j : ZMod N) : (j.val / (N : ℝ) : ℝ) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (by exact_mod_cast (val_lt j).le)⟩

/-- The Fourier mode {lean}`n` on {lean}`AddCircle T`, $`T \ne 0`, at the node {lean}`T * j.val / N`
is the standard additive character at $`j \cdot n`. This is {name}`fourier_val_div_eq_stdAddChar`
rescaled from the unit circle. -/
theorem fourier_mul_val_div_eq_stdAddChar {T : ℝ} (hT : T ≠ 0) (j : ZMod N) (n : ℤ) :
    AddCircle.fourier n ((T * j.val / N : ℝ) : AddCircle T) = stdAddChar (j * (n : ZMod N)) := by
  rw [← fourier_val_div_eq_stdAddChar, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- *Orthogonality of the characters, averaged.* Summing $`N^{-1} w^{-jk} w^{jl} c` over
$`j \in \operatorname{ZMod}(N)`, with $`w^{jm} = \operatorname{stdAddChar}(j \cdot m)`, gives
{lean}`c` if $`l \equiv k(\operatorname{mod}(N))` and $`0` otherwise. -/
theorem sum_inv_mul_stdAddChar_mul (k l : ℤ) (c : ℂ) :
    ∑ j : ZMod N, (N : ℂ)⁻¹ * (stdAddChar (-(j * (k : ZMod N))) *
      (stdAddChar (j * (l : ZMod N)) * c)) =
      if ((l - k : ℤ) : ZMod N) = 0 then c else 0 := by
  have h (j : ZMod N) :
      stdAddChar (-(j * (k : ZMod N))) * (stdAddChar (j * (l : ZMod N)) * c) =
      stdAddChar (j * ((l - k : ℤ) : ZMod N)) * c := by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    push_cast
    ring_nf
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul,
    AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), card]
  split_ifs
  · exact inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℂ)).2 (NeZero.ne N)) c
  · simp

/-- *The Fourier transform of a function of the reduction modulo a divisor.* For $`v \mid N` and
$`L = N / v`, the discrete Fourier transform modulo {lean}`N` of $`j \mapsto f(j \bmod v)` is
$`L \cdot \mathcal{F} f m` at $`k = L m`, and vanishes at the {lean}`k` that are not multiples of
$`L`. -/
theorem dft_comp_natCast_val (hv : v ∣ N) (f : ZMod v → E) (k : ℤ) :
    𝓕 (fun j : ZMod N ↦ f (j.val : ZMod v)) (k : ZMod N) =
      if ((N / v : ℕ) : ℤ) ∣ k then (N / v) • 𝓕 f ((k / (N / v : ℕ) : ℤ) : ZMod v) else 0 := by
  set L := N / v
  have hN : N = v * L := (Nat.mul_div_cancel' hv).symm
  have hL : L ≠ 0 := fun h ↦ NeZero.ne N (by rw [hN, h, mul_zero])
  rw [dft_apply]
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hL), dft_apply,
      ← sum_comp_natCast_val hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    -- the character modulo `N` at `-j L m` is the character modulo `v` at `-j m`
    have h₁ : -(j * ((L * m : ℤ) : ZMod N)) = (((L : ℤ) * -((j.val : ℤ) * m) : ℤ) : ZMod N) := by
      push_cast
      rw [natCast_zmod_val]
      ring
    have h₂ : -(((j.val : ℕ) : ZMod v) * (m : ZMod v)) = ((-((j.val : ℤ) * m) : ℤ) : ZMod v) := by
      push_cast
      ring
    rw [h₁, h₂, stdAddChar_intCast_natCast_mul hN]
  · -- translating by `v` fixes the reduction and multiplies the transform by `e(-v k / N) ≠ 1`
    set T : ZMod N → E := fun j ↦ stdAddChar (-(j * (k : ZMod N))) • f (j.val : ZMod v)
    have hred (j : ZMod N) : (((j + v).val : ℕ) : ZMod v) = (j.val : ZMod v) := by
      rw [natCast_val, natCast_val, cast_add hv, cast_natCast hv, natCast_self, add_zero]
    have hshift : ∑ j, T j = stdAddChar (-((v : ZMod N) * (k : ZMod N))) • ∑ j, T j := by
      rw [Finset.smul_sum]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (v : ZMod N)) T]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [T, Equiv.coe_addRight, hred, smul_smul]
      rw [← AddChar.map_add_eq_mul]
      congr 2
      ring
    have hne : stdAddChar (-((v : ZMod N) * (k : ZMod N))) ≠ 1 := by
      intro h
      rw [← AddChar.map_zero_eq_one (stdAddChar (N := N)), injective_stdAddChar.eq_iff,
        neg_eq_zero] at h
      have h' : ((v * k : ℤ) : ZMod N) = 0 := by
        push_cast
        exact h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN, Nat.cast_mul] at h'
      exact hk ((mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne v)).mp h')
    have h0 : (1 - stdAddChar (-((v : ZMod N) * (k : ZMod N)))) • ∑ j, T j = 0 := by
      rw [sub_smul, one_smul, ← hshift, sub_self]
    exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)

/-- *Integrality of the discrete Fourier transform.* If a subring $`R \subseteq \mathbb{C}` contains
the {lean}`N`-th roots of unity, the discrete Fourier transform of an {lean}`R`-valued function on
{lean}`ZMod N` is {lean}`R`-valued. -/
theorem dft_apply_mem {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ R) {Φ : ZMod N → ℂ}
    (hΦ : ∀ j, Φ j ∈ R) (k : ZMod N) : 𝓕 Φ k ∈ R := by
  rw [dft_apply]
  refine R.sum_mem fun j _ ↦ ?_
  rw [smul_eq_mul]
  refine R.mul_mem (hR _ ?_) (hΦ j)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_self, zero_mul, AddChar.map_zero_eq_one]

omit [NeZero v] [AddCommGroup E] [Module ℂ E] in
/-- Let {lean}`σ` be a coefficient map with
$`\sigma(\operatorname{stdAddChar}(j)) = \operatorname{stdAddChar}(d \cdot j)` for a unit {lean}`d`.
If the input {lean}`Ψ` is obtained from {lean}`Φ` by conjugating its values and moving the residue
variable, $`\Psi(d \cdot j) = \sigma(\Phi(j))`, then {lean}`σ (𝓕 Φ k) = 𝓕 Ψ k` at the same frequency
{lean}`k`. No continuity of the coefficient map is required. -/
theorem map_dft_of_comp_unitMul {σ : ℂ →+* ℂ} {d : (ZMod N)ˣ}
    (hσ : ∀ j : ZMod N, σ (stdAddChar j) = stdAddChar ((d : ZMod N) * j))
    {Φ Ψ : ZMod N → ℂ} (hΦ : ∀ j, Ψ ((d : ZMod N) * j) = σ (Φ j)) (k : ZMod N) :
    σ (𝓕 Φ k) = 𝓕 Ψ k := by
  have hmap : σ (𝓕 Φ k) = 𝓕 (fun j ↦ σ (Φ j)) ((d : ZMod N) * k) := by
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul, hσ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_neg, mul_left_comm]
  simp only [hmap, ← hΦ, dft_comp_unitMul, Units.inv_mul_cancel_left]

/-- The symplectic characters of $`\operatorname{ZMod}(N)^2` are orthogonal: summed over $`x`, the
product of $`\operatorname{stdAddChar}(a_1(x_0) - a_0(x_1))` and
$`\operatorname{stdAddChar}(x_1(y_0) - x_0(y_1))` is $`N^2` if $`y = a` and $`0` otherwise. -/
theorem sum_stdAddChar_symplectic_mul (a y : Fin 2 → ZMod N) :
    ∑ x : Fin 2 → ZMod N,
      stdAddChar (a 1 * x 0 - a 0 * x 1) * stdAddChar (x 1 * y 0 - x 0 * y 1) =
        if y = a then (N : ℂ) ^ 2 else 0 := by
  have hsplit (x : Fin 2 → ZMod N) :
      stdAddChar (a 1 * x 0 - a 0 * x 1) * stdAddChar (x 1 * y 0 - x 0 * y 1) =
        stdAddChar (x 0 * (a 1 - y 1)) * stdAddChar (x 1 * (y 0 - a 0)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    ring_nf
  have hψ := isPrimitive_stdAddChar N
  simp_rw [hsplit]
  rw [← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ hψ, AddChar.sum_mulShift _ hψ, card]
  have hya : y = a ↔ a 1 - y 1 = 0 ∧ y 0 - a 0 = 0 := by
    simp only [sub_eq_zero]
    refine ⟨by rintro rfl; simp, fun ⟨h1, h0⟩ ↦ ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  by_cases h1 : a 1 - y 1 = 0 <;> by_cases h0 : y 0 - a 0 = 0 <;> simp [hya, h0, h1, sq]

omit [NeZero v] in
/-- The symplectic character $`x \mapsto \operatorname{stdAddChar}(a_1 x_0 - a_0 x_1)` of
$`\operatorname{ZMod}(N)^2` sums to $`N^2` if $`a = 0` and to $`0` otherwise. -/
theorem sum_stdAddChar_symplectic (a : Fin 2 → ZMod N) :
    ∑ x : Fin 2 → ZMod N, stdAddChar (a 1 * x 0 - a 0 * x 1) =
      if a = 0 then (N : ℂ) ^ 2 else 0 := by
  simpa [eq_comm] using sum_stdAddChar_symplectic_mul a 0

omit [NeZero v] in
/-- The discrete Fourier transform of the additive character $`j \mapsto e^{2\pi i b j / N}` is
{lean}`N` times the indicator function of {lean}`b`. -/
theorem dft_stdAddChar_mul (b : ZMod N) :
    𝓕 (fun j ↦ stdAddChar (b * j)) = fun k ↦ if k = b then (N : ℂ) else 0 := by
  ext k
  rw [dft_apply]
  simp only [smul_eq_mul, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [show -(j * k) + b * j = j * (b - k) by ring],
    AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), card]
  simp only [sub_eq_zero, eq_comm, Nat.cast_ite, Nat.cast_zero]

omit [NeZero v] in
/-- The discrete Fourier transform of the constant function {lean}`c` is $`N c` times the indicator
function of $`0`. -/
theorem dft_const (c : E) :
    𝓕 (fun _ : ZMod N ↦ c) = fun k ↦ if k = 0 then (N : ℂ) • c else 0 := by
  ext k
  have h := congr_fun (dft_stdAddChar_mul (N := N) 0) k
  simp only [zero_mul, AddChar.map_zero_eq_one, dft_apply, smul_eq_mul, mul_one] at h
  rw [dft_apply, ← Finset.sum_smul, h]
  split_ifs <;> simp

section Parseval

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- *Parseval's identity* for the unnormalized discrete Fourier transform on {lean}`ZMod N`:
$`\sum_k \langle \mathcal{F} \Phi(k), \mathcal{F} \Psi(k) \rangle = N \sum_j \langle \Phi(j), \Psi(j) \rangle`.
For $`H = \mathbb{C}`, where $`\langle a, b \rangle = \operatorname{conj}(a) \cdot b`, this is
$`\sum_k \operatorname{conj}(\mathcal{F} \Phi(k)) \cdot \mathcal{F} \Psi(k) = N \sum_j \operatorname{conj}(\Phi(j)) \cdot \Psi(j)`.
-/
theorem sum_inner_dft_dft (Φ Ψ : ZMod N → H) :
    ∑ k, ⟪𝓕 Φ k, 𝓕 Ψ k⟫_ℂ = N * ∑ j, ⟪Φ j, Ψ j⟫_ℂ := by
  -- expanding the left transform and summing over `k` first gives the double transform of `Φ`
  have h (j : ZMod N) :
      ⟪𝓕 (𝓕 Φ) (-j), Ψ j⟫_ℂ = ∑ k, stdAddChar (-(j * k)) * ⟪𝓕 Φ k, Ψ j⟫_ℂ := by
    simp [dft_apply (𝓕 Φ), sum_inner, inner_smul_left, ← AddChar.map_neg_eq_conj, mul_comm]
  simp_rw [dft_dft, neg_neg, inner_smul_left, Complex.conj_natCast] at h
  simp_rw [Finset.mul_sum, h, dft_apply Ψ, inner_sum, inner_smul_right]
  exact Finset.sum_comm

/-- *Parseval's identity* in norm form:
$`\sum_k \|\mathcal{F} \Phi(k)\|^2 = N \sum_j \|\Phi(j)\|^2`. -/
theorem sum_norm_sq_dft (Φ : ZMod N → H) : ∑ k, ‖𝓕 Φ k‖ ^ 2 = N * ∑ j, ‖Φ j‖ ^ 2 := by
  have h := sum_inner_dft_dft Φ Φ
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

end Parseval

section Convolution

open DiscreteConvolution

variable {E' F : Type*} [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F] [Module ℂ F]
  [TopologicalSpace F]

/-- *The cyclic convolution theorem.* The discrete Fourier transform of the convolution
$`(\Phi \star_{+}[L] \Psi)(x) = \sum_a L(\Phi(a), \Psi(x - a))` on {lean}`ZMod N` through a
$`\mathbb{C}`-bilinear map {lean}`L` is {lean}`fun k ↦ L (𝓕 Φ k) (𝓕 Ψ k)`. -/
@[simp]
theorem dft_addConvolution (L : E →ₗ[ℂ] E' →ₗ[ℂ] F) (Φ : ZMod N → E) (Ψ : ZMod N → E') :
    𝓕 (Φ ⋆₊[L] Ψ) = fun k ↦ L (𝓕 Φ k) (𝓕 Ψ k) := by
  ext k
  simp only [dft_apply, addConvolution_eq_tsum_sub, tsum_fintype, map_sum, LinearMap.map_smul₂,
    LinearMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  -- for fixed `y`, substitute `x = d + y` and split `e(-(d + y) k / N) = e(-d k / N) e(-y k / N)`
  refine Finset.sum_congr rfl fun y _ ↦
    (Fintype.sum_equiv (Equiv.addRight y) _ _ fun d ↦ ?_).symm
  rw [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul, mul_smul,
    LinearMap.map_smul]

/-- *The cyclic convolution theorem* for functions with values in a $`\mathbb{C}`-algebra, not
necessarily unital or associative: the discrete Fourier transform of
$`(\Phi \star_{r+} \Psi)(x) = \sum_a \Phi(a) \cdot \Psi(x - a)` on {lean}`ZMod N` is the pointwise
product {lean}`𝓕 Φ * 𝓕 Ψ`. -/
@[simp]
theorem dft_addRingConvolution {R : Type*} [NonUnitalNonAssocRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [TopologicalSpace R] (Φ Ψ : ZMod N → R) :
    𝓕 (Φ ⋆ᵣ₊ Ψ) = 𝓕 Φ * 𝓕 Ψ := by
  have h : Φ ⋆ᵣ₊ Ψ = Φ ⋆₊[LinearMap.mul ℂ R] Ψ := by
    ext x
    simp only [addRingConvolution_eq_tsum_sub, addConvolution_eq_tsum_sub, LinearMap.mul_apply']
  ext k
  simp only [h, dft_addConvolution, LinearMap.mul_apply', Pi.mul_apply]

end Convolution

end ZMod

open scoped ZMod

/-- The normalized inverse Fourier coefficient of a primitive character at {lean}`k` is its Gauss
sum divided by the modulus, times the inverse character at {lean}`k`. -/
theorem DirichletCharacter.IsPrimitive.invDFT_apply {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (k : ZMod N) :
    𝓕⁻ (χ : ZMod N → ℂ) k = (gaussSum χ ZMod.stdAddChar / (N : ℂ)) * χ⁻¹ k := by
  rw [ZMod.invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, smul_eq_mul]
  ring
