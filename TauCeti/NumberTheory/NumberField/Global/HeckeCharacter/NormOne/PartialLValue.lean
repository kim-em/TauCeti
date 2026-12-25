/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.ContinuationAtOne
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial L-values of characters of the norm-one torus

Let $`E` be a CM field, $`\nu` an automorphic character of its norm-one torus $`U(1)`, with base
change the Hecke character $`\nu_E(x) = \nu(x / \operatorname{conj}(x))` of $`E`
({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom)}`ofNormOneHom`), $`\varpi` a
family of uniformizers of the completions $`E_v`, and $`S` a set of finite places. The *partial
Euler product*
({forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialEulerProduct)}`normOnePartialEulerProduct`)
is

  $`L^S(s, \nu) = \prod_{v \notin S \cup \operatorname{conj} S} (1 - \nu_E(\varpi_v) N(v)^{-s})^{-1}`,

the Euler product of $`\nu_E` with the factors at $`S` and at the conjugates of its places removed.
It converges for $`\operatorname{Re} s > 1`. The *partial L-value*
({forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValue)}`normOnePartialLValue`)
at a real $`z \ge 1` is the Euler product for $`z > 1`, and its limit as $`x \to 1^+` at $`z = 1`,
which exists and is nonzero when $`\nu` has nonzero weight and $`S` is finite
({forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.tendsto_normOnePartialEulerProduct_normOnePartialLValue_one)}`tendsto_normOnePartialEulerProduct_normOnePartialLValue_one`,
{forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValue_ne_zero)}`normOnePartialLValue_ne_zero`).
The Euler factors do not depend on the uniformizers at the places where $`\nu_E` is unramified, so
neither does $`L^S(z, \nu)` when $`\nu_E` is unramified outside $`S \cup \operatorname{conj}(S)`.

For $`e \in \mathbb{N}`, the *product of partial L-values*
({forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd)}`normOnePartialLValueProd`)
is

  $`L_*(S, \nu, e) = \left(\prod_{v \in S} N(v)\right)^{e^2} \prod_{z = 1}^{e} |L^S(z, \nu)|^2`,

and $`L_*(S, \nu, -e) = L_*(S, \nu, e)^{-1}` extends it to the integers
({forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProdInt)}`normOnePartialLValueProdInt`).
These are the normalising factors of the theta integrals with finite data at $`S`.

## Main definitions

All declarations are in the namespace {name}`TauCeti.GlobalNumberFields.HeckeCharacter`.


* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialEulerProduct)}`normOnePartialEulerProduct`:
  $`L^S(s, \nu)` for complex $`s`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValue)}`normOnePartialLValue`:
  $`L^S(z, \nu)` for real $`z \ge 1`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd)}`normOnePartialLValueProd`:
  $`L_*(S, \nu, e)` for $`e \in \mathbb{N}`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProdInt)}`normOnePartialLValueProdInt`:
  $`L_*(S, \nu, e)` for $`e \in \mathbb{Z}`.

## Main results

* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.tendsto_normOnePartialEulerProduct_normOnePartialLValue_one)}`tendsto_normOnePartialEulerProduct_normOnePartialLValue_one`:
  for $`\nu` of nonzero weight, uniformizers $`\varpi` and finite $`S`,
  $`L^S(x, \nu) \to L^S(1, \nu)` as $`x \to 1^+`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValue_ne_zero)}`normOnePartialLValue_ne_zero`:
  under the same hypotheses, $`L^S(z, \nu) \ne 0`, in particular for real $`z \ge 1`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd_pos)}`normOnePartialLValueProd_pos`,
  {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProdInt_pos)}`normOnePartialLValueProdInt_pos`:
  then $`L_*(S, \nu, e) > 0`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd_succ)}`normOnePartialLValueProd_succ`:
  $`L_*(e + 1) = \left(\prod_{v \in S} N(v)\right)^{2e + 1} |L^S(e + 1, \nu)|^2 L_*(e)`.

## References

Adapted from the source's product of partial L-values and its extension to the integers in
[src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean][FiniteTateIntegral], and from the source's
L-function of an automorphic character in
[src/Lib/ClassField/Avatar/HeckeBaseChange.lean][HeckeBaseChange], of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the partial L-value is a limit along the reals greater
than $`z` at every $`z`; here it is the Euler product for $`z > 1` and the limit at $`1`, and the
uniformizers are a parameter, as in the continuation theorem
{name (full := TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero)}`exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero`
that the limit at $`1` rests on.

[FiniteTateIntegral]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean
[HeckeBaseChange]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  (ν : normOneAutomorphicCharacters E) (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
  (S : Set (HeightOneSpectrum (𝓞 E)))

/-- The *partial Euler product*
$`L^S(s, \nu) = \prod_{v \notin S \cup \operatorname{conj} S} (1 - \nu_E(\varpi_v) N(v)^{-s})^{-1}`
of the base change $`\nu_E` of {lean}`ν`, with the factors at the places of {lean}`S` and at their
conjugates removed, computed with the family {lean}`ϖ`, meant to be uniformizers. It converges for
$`\operatorname{Re} s > 1`. -/
def normOnePartialEulerProduct (s : ℂ) : ℂ :=
  primeEulerProduct ((S ∪ conjPlace ⁻¹' S)ᶜ.indicator
    fun v ↦ ((ofNormOneHom ν).finiteComponent v (ϖ v) : ℂ)) s

/-- The defining formula of {name}`normOnePartialEulerProduct`. -/
theorem normOnePartialEulerProduct_def (s : ℂ) :
    normOnePartialEulerProduct ν ϖ S s = primeEulerProduct ((S ∪ conjPlace ⁻¹' S)ᶜ.indicator
      fun v ↦ ((ofNormOneHom ν).finiteComponent v (ϖ v) : ℂ)) s :=
  (rfl)

/-- The *partial L-value* $`L^S(z, \nu)` at a real $`z \ge 1`: the partial Euler product for
$`z > 1`, and its limit as $`x \to 1^+` at $`z = 1`. Below $`1` it takes the value at $`1`, a junk
value. -/
def normOnePartialLValue (z : ℝ) : ℂ :=
  if 1 < z then normOnePartialEulerProduct ν ϖ S z
  else limUnder (𝓝[>] (1 : ℝ)) fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x

/-- For real $`z > 1` the partial L-value is the partial Euler product. -/
theorem normOnePartialLValue_of_one_lt {z : ℝ} (hz : 1 < z) :
    normOnePartialLValue ν ϖ S z = normOnePartialEulerProduct ν ϖ S z := by
  simp [normOnePartialLValue, hz]

/-- For real $`z \le 1` the partial L-value is the limit of the partial Euler product as
$`x \to 1^+`, its value at $`1`. -/
theorem normOnePartialLValue_of_le_one {z : ℝ} (hz : z ≤ 1) :
    normOnePartialLValue ν ϖ S z =
      limUnder (𝓝[>] (1 : ℝ)) fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x := by
  simp [normOnePartialLValue, not_lt.2 hz]

/-- The partial L-value at $`1` is the limit of the partial Euler product as $`x \to 1^+`. -/
theorem normOnePartialLValue_one :
    normOnePartialLValue ν ϖ S 1 =
      limUnder (𝓝[>] (1 : ℝ)) fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x :=
  normOnePartialLValue_of_le_one ν ϖ S le_rfl

/-- The *product of partial L-values*
$`L_*(S, \nu, e) = \left(\prod_{v \in S} N(v)\right)^{e^2} \prod_{z = 1}^{e} |L^S(z, \nu)|^2` for
$`e \in \mathbb{N}`, with $`N(v)` the absolute norm of $`v`. -/
def normOnePartialLValueProd (e : ℕ) : ℝ :=
  (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ e ^ 2 *
    ∏ z ∈ Finset.Icc 1 e, ‖normOnePartialLValue ν ϖ S z‖ ^ 2

/-- The defining formula of {name}`normOnePartialLValueProd`. -/
theorem normOnePartialLValueProd_def (e : ℕ) :
    normOnePartialLValueProd ν ϖ S e = (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ e ^ 2 *
      ∏ z ∈ Finset.Icc 1 e, ‖normOnePartialLValue ν ϖ S z‖ ^ 2 :=
  (rfl)

/-- $`L_*(S, \nu, 0) = 1`. -/
@[simp]
theorem normOnePartialLValueProd_zero : normOnePartialLValueProd ν ϖ S 0 = 1 := by
  simp [normOnePartialLValueProd_def]

/-- The recursion
$`L_*(e + 1) = \left(\prod_{v \in S} N(v)\right)^{2e + 1} |L^S(e + 1, \nu)|^2 L_*(e)`. -/
theorem normOnePartialLValueProd_succ (e : ℕ) :
    normOnePartialLValueProd ν ϖ S (e + 1) = (∏ᶠ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (2 * e + 1) *
      ‖normOnePartialLValue ν ϖ S (e + 1 : ℕ)‖ ^ 2 * normOnePartialLValueProd ν ϖ S e := by
  rw [normOnePartialLValueProd_def, normOnePartialLValueProd_def,
    Finset.prod_Icc_succ_top (by omega), show (e + 1) ^ 2 = 2 * e + 1 + e ^ 2 by ring, pow_add]
  ring

/-- The product $`L_*(S, \nu, e)` for every integer {lean}`e`, extended to negative {lean}`e` by
$`L_*(S, \nu, -e) = L_*(S, \nu, e)^{-1}`. -/
def normOnePartialLValueProdInt (e : ℤ) : ℝ :=
  normOnePartialLValueProd ν ϖ S e.toNat / normOnePartialLValueProd ν ϖ S (-e).toNat

/-- On natural numbers the integer extension is $`L_*(S, \nu, e)`. -/
@[simp]
theorem normOnePartialLValueProdInt_natCast (e : ℕ) :
    normOnePartialLValueProdInt ν ϖ S e = normOnePartialLValueProd ν ϖ S e := by
  simp [normOnePartialLValueProdInt]

/-- $`L_*(S, \nu, -e) = L_*(S, \nu, e)^{-1}`. -/
@[simp]
theorem normOnePartialLValueProdInt_neg (e : ℤ) :
    normOnePartialLValueProdInt ν ϖ S (-e) = (normOnePartialLValueProdInt ν ϖ S e)⁻¹ := by
  simp [normOnePartialLValueProdInt]


section NonzeroWeight

variable {ν ϖ S} {μ : InfinitePlace E → ℤ}
  (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
    (ν.val x : ℂ) = ∏ w, InfinitePlace.Completion.extensionEmbedding w
      (w.ideleInfiniteCoord x.val : w.Completion) ^ μ w)
  (hne : μ ≠ 0) (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
  (hS : S.Finite)

include he hne hϖ hS

/-- The continuation at $`1` of the partial Euler product of a character of nonzero weight: a
function $`F`, nonzero at real $`s \ge 1`, that is $`L^S(s, \nu)` for real $`s > 1` and the limit of
$`L^S(x, \nu)` as $`x \to 1^+` at $`1`. -/
private theorem exists_tendsto_normOnePartialEulerProduct :
    ∃ F : ℂ → ℂ, Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1) (𝓝 (F 1)) ∧
      (∀ s : ℝ, 1 < s → F s = normOnePartialEulerProduct ν ϖ S s) ∧ ∀ s : ℝ, 1 ≤ s → F s ≠ 0 := by
  obtain ⟨F, hF, -, -, hF_real, hF_ne⟩ := exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero
    (mem_normOneAutomorphicCharacters_iff.mp ν.property) he hne hϖ
    (hS.union (hS.preimage (Function.Involutive.injective conjPlace_conjPlace).injOn))
  have hF_eq (s : ℝ) (hs : 1 < s) : F s = normOnePartialEulerProduct ν ϖ S s := by
    rw [normOnePartialEulerProduct_def, ofNormOneHom_apply]
    exact hF_real s hs
  -- `x ↦ F x` is continuous at `1` along the reals, and agrees with the Euler product for `x > 1`.
  have h_cont : Tendsto (fun x : ℝ ↦ F x) (𝓝[>] 1) (𝓝 (F 1)) :=
    (hF.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt Complex.ofReal_one).tendsto
      |>.mono_left nhdsWithin_le_nhds
  exact ⟨F, h_cont.congr' (eventually_nhdsWithin_of_forall hF_eq), hF_eq, hF_ne⟩

/-- For a character {lean}`ν` of nonzero weight, uniformizers {lean}`ϖ` and a finite set {lean}`S`,
the partial Euler product $`L^S(x, \nu)` tends to $`L^S(1, \nu)` as $`x \to 1^+`. -/
theorem tendsto_normOnePartialEulerProduct_normOnePartialLValue_one :
    Tendsto (fun x : ℝ ↦ normOnePartialEulerProduct ν ϖ S x) (𝓝[>] 1)
      (𝓝 (normOnePartialLValue ν ϖ S 1)) := by
  obtain ⟨F, h_tendsto, -, -⟩ := exists_tendsto_normOnePartialEulerProduct he hne hϖ hS
  rwa [normOnePartialLValue_one, h_tendsto.limUnder_eq]

/-- For a character {lean}`ν` of nonzero weight, uniformizers {lean}`ϖ` and a finite set {lean}`S`,
the partial L-value $`L^S(z, \nu)` does not vanish, in particular at every real $`z \ge 1`. -/
theorem normOnePartialLValue_ne_zero (z : ℝ) : normOnePartialLValue ν ϖ S z ≠ 0 := by
  obtain ⟨F, h_tendsto, hF_eq, hF_ne⟩ := exists_tendsto_normOnePartialEulerProduct he hne hϖ hS
  by_cases hz : 1 < z
  · rw [normOnePartialLValue_of_one_lt _ _ _ hz, ← hF_eq z hz]
    exact hF_ne z hz.le
  · rw [normOnePartialLValue_of_le_one _ _ _ (not_lt.1 hz), h_tendsto.limUnder_eq]
    simpa using hF_ne 1 le_rfl

/-- For a character {lean}`ν` of nonzero weight, uniformizers {lean}`ϖ` and a finite set {lean}`S`,
$`L_*(S, \nu, e) > 0` for every $`e \in \mathbb{N}`. -/
theorem normOnePartialLValueProd_pos (k : ℕ) : 0 < normOnePartialLValueProd ν ϖ S k := by
  rw [normOnePartialLValueProd_def]
  refine mul_pos (pow_pos (finprod_mem_induction (0 < ·) one_pos (fun _ _ ↦ mul_pos)
    fun v _ ↦ ?_) _) (Finset.prod_pos fun z _ ↦ ?_)
  · exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos
  · exact pow_pos (norm_pos_iff.2 (normOnePartialLValue_ne_zero he hne hϖ hS z)) _

/-- For a character {lean}`ν` of nonzero weight, uniformizers {lean}`ϖ` and a finite set {lean}`S`,
$`L_*(S, \nu, e) > 0` for every integer $`e`. -/
theorem normOnePartialLValueProdInt_pos (k : ℤ) : 0 < normOnePartialLValueProdInt ν ϖ S k :=
  div_pos (normOnePartialLValueProd_pos he hne hϖ hS _)
    (normOnePartialLValueProd_pos he hne hϖ hS _)

end NonzeroWeight

end TauCeti.GlobalNumberFields.HeckeCharacter
