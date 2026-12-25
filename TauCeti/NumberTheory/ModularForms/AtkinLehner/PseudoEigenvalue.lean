/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic
import TauCeti.NumberTheory.ModularForms.Petersson.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Li pseudo-eigenvalue of a newform at an exact divisor

Let $`f` be a newform of level $`N`, weight $`k` and nebentypus $`\chi = \chi_Q \cdot \chi_{N/Q}`,
split along an exact divisor $`Q \parallel N`. Write
$`\mathcal{W}_Q = (\sqrt{Q})^{2 - k} \cdot (\cdot \mid[k] W)` for the normalized slash by the
Atkin–Li matrix $`W = \operatorname{atkinLiMatrix}(N, Q)`, whose lower-right entry is $`1` modulo
$`N / Q`. Then $`\mathcal{W}_Q f = \lambda_Q(f) \cdot g`, where $`g` =
{name}`HeckeRing.GL2.Newform.atkinLehnerTransform` of $`f` and $`h` is the newform of nebentypus
$`\chi_Q^{-1} \cdot \chi_{N/Q}` on the line of $`\mathcal{W}_Q f`. The scalar $`\lambda_Q(f)` is the
*pseudo-eigenvalue* of Atkin and Li. The choice of $`W` matters: another Atkin–Lehner matrix for
$`Q` changes $`\lambda_Q(f)` by a value of $`\chi`, and under the Atkin–Li normalization
$`\mathcal{W}_Q \circ \mathcal{W}_Q` is the constant $`\chi_Q(-1) \chi_{N/Q}(Q)^{-1}` on
$`S_k(N, \chi)`.

The operator identities give:

* The product law $`\lambda_Q(f) \cdot \lambda_Q(g) = \chi_Q(-1) \chi_{N/Q}(Q)^{-1}`, from the
  square of $`\mathcal{W}_Q` and the fact that transporting twice returns $`f`.
* The two endpoints: at $`Q = 1` the Atkin–Li matrix lies in $`\Gamma_1(N)`, so $`\lambda_1(f) = 1`;
  at $`Q = N` it is $`\gamma W_N` for the Fricke matrix $`W_N` and some $`\gamma \in \Gamma_0(N)` of
  diamond label $`-1`, so $`g = f_{\rho}` and $`\lambda_N(f)` is $`\chi(-1)` times the Fricke
  pseudo-eigenvalue.
* The norm identity $`|\lambda_Q(f)|^2 \langle g, g \rangle = \langle f, f \rangle`, from the
  Petersson unitarity of $`\mathcal{W}_Q`. Hence $`|\lambda_Q(f)| = 1` exactly when $`f` and $`g`
  have the same Petersson norm.
* Explicit identification of $`g` in the two split cases: if $`\chi_Q` is trivial then $`g = f`, and
  $`f` is a genuine $`\mathcal{W}_Q`-eigenform with $`\lambda_Q(f)^2 = \chi_{N/Q}(Q)^{-1}`; if
  $`\chi_{N/Q}` is trivial then $`g = f_{\rho}` is the conjugate newform.

For a general nebentypus, $`|\lambda_Q(f)| = 1` follows from the equality of Petersson norms
$`\langle g, g \rangle = \langle f, f \rangle`. First, $`|a_n(g)| = |a_n(f)|` for every $`n`: at
good primes $`p \nmid N` the Hecke recurrence yields $`a_{p^r}(g) = \chi_Q(p)^{-r} a_{p^r}(f)`; at
bad primes $`p \mid N` transport preserves the conductor of the nebentypus so Li's classification
fixes $`|a_p|` and $`a_{p^r} = a_p^r` extends this to prime powers; multiplicativity then covers all
$`n`. Rankin–Selberg unfolding
({name}`CuspForm.peterssonInnerCosets_self_eq_of_norm_qExpansion_coeff_eq`) then forces
$`\langle g, g \rangle = \langle f, f \rangle`, and hence $`|\lambda_Q(f)| = 1` and
$`\lambda_Q(g) = \chi_Q(-1) \chi_{N/Q}(Q)^{-1} \cdot \operatorname{conj}(\lambda_Q(f))`.

## Main definitions

All declarations are in the namespace {name}`HeckeRing.GL2.Newform`.

* {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue)}`atkinLehnerPseudoEigenvalue`:
  the pseudo-eigenvalue $`\lambda_Q(f)`.

## Main results

* {forward (full := HeckeRing.GL2.Newform.smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul)}`smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul`:
  $`\mathcal{W}_Q f = \lambda_Q(f) \cdot g`, with uniqueness of the scalar in
  {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_eq_of_atkinLehnerOperatorGamma1Cusp_eq_smul)}`atkinLehnerPseudoEigenvalue_eq_of_atkinLehnerOperatorGamma1Cusp_eq_smul`.
* {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform)}`atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform`:
  the product law, with the two factors of the nebentypus read off as values of $`\chi` at CRT
  units; and
  {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform_of_χ_eq_mul)}`atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform_of_χ_eq_mul`
  for a given splitting $`\chi = \chi_Q \cdot \chi_{N/Q}`.
* {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_one)}`atkinLehnerPseudoEigenvalue_one`:
  $`\lambda_1(f) = 1`.
* {forward (full := HeckeRing.GL2.Newform.atkinLehnerTransform_self)}`atkinLehnerTransform_self`,
  {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_self)}`atkinLehnerPseudoEigenvalue_self`:
  at $`Q = N` the transported newform is $`f_{\rho}` and $`\lambda_N(f) = \chi(-1)` times
  {name}`HeckeRing.GL2.Newform.frickePseudoEigenvalue` of $`f`.
* {forward (full := HeckeRing.GL2.Newform.norm_atkinLehnerPseudoEigenvalue_eq_one_iff)}`norm_atkinLehnerPseudoEigenvalue_eq_one_iff`:
  $`|\lambda_Q(f)| = 1` if and only if $`\langle g, g \rangle = \langle f, f \rangle`.
* {forward (full := HeckeRing.GL2.Newform.conductor_dirichletLift_atkinLehnerTransform)}`conductor_dirichletLift_atkinLehnerTransform`:
  Atkin–Lehner transport preserves the conductor of the nebentypus.
* {forward (full := HeckeRing.GL2.Newform.norm_qExpansion_coeff_atkinLehnerTransform)}`norm_qExpansion_coeff_atkinLehnerTransform`:
  $`|a_n(g)| = |a_n(f)|` for every $`n`.
* {forward (full := HeckeRing.GL2.Newform.peterssonInnerCosets_atkinLehnerTransform)}`peterssonInnerCosets_atkinLehnerTransform`:
  $`\langle g, g \rangle = \langle f, f \rangle` for every nebentypus.
* {forward (full := HeckeRing.GL2.Newform.norm_atkinLehnerPseudoEigenvalue)}`norm_atkinLehnerPseudoEigenvalue`:
  $`|\lambda_Q(f)| = 1` for every nebentypus.
* {forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_atkinLehnerTransform)}`atkinLehnerPseudoEigenvalue_atkinLehnerTransform`:
  $`\lambda_Q(g) = \chi_Q(-1) \chi_{N/Q}(Q)^{-1} \cdot \operatorname{conj}(\lambda_Q(f))`.
* {forward (full := HeckeRing.GL2.Newform.atkinLehnerTransform_eq_self_of_χ_eq_comp_right)}`atkinLehnerTransform_eq_self_of_χ_eq_comp_right`:
  if $`\chi` is pulled back from a character modulo $`N / Q`, then $`g = f` and
  $`\lambda_Q(f)^2 = \chi_{N/Q}(Q)^{-1}`
  ({forward (full := HeckeRing.GL2.Newform.atkinLehnerPseudoEigenvalue_sq_of_χ_eq_comp_right)}`atkinLehnerPseudoEigenvalue_sq_of_χ_eq_comp_right`).
* {forward (full := HeckeRing.GL2.Newform.atkinLehnerTransform_eq_conj_of_χ_eq_comp_left)}`atkinLehnerTransform_eq_conj_of_χ_eq_comp_left`:
  if $`\chi` is pulled back from a character modulo $`Q`, then $`g = f_{\rho}`.

## References

* A. O. L. Atkin and W.-C. W. Li, _Twists of newforms and pseudo-eigenvalues of W-operators_,
  Invent. Math. *48* (1978), 221–243, §1 (Theorem 1.1).
* {cite "miyake1989"}[T. Miyake, _Modular forms_], Theorem 4.6.16.
-/

public noncomputable section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane TauCeti
open scoped MatrixGroups ModularForm TauCeti.ExactDivisor ComplexConjugate

namespace HeckeRing.GL2.Newform

variable {N Q : ℕ} [NeZero N] {k : ℤ}

/-- *The Atkin–Li pseudo-eigenvalue* $`\lambda_Q(f)` of a newform {lean}`f` at an exact divisor
{lean}`Q` of the level: the scalar with $`\mathcal{W}_Q f = \lambda_Q(f) \cdot g`, where
$`\mathcal{W}_Q` is the slash by the Atkin–Li matrix {lean}`atkinLiMatrix N Q` normalized by
$`(\sqrt{Q})^{2 - k}` and $`g = \operatorname{atkinLehnerTransform}(f, h)` is the transported
newform. Since $`g` has first Fourier coefficient $`1`, it is the first Fourier coefficient of
$`\mathcal{W}_Q f`. -/
def atkinLehnerPseudoEigenvalue (f : Newform N k) (h : Q ∥ N) : ℂ :=
  atkinLehnerNormalizer Q k * (qExpansion 1 (atkinLehnerOperatorGamma1Cusp h.pos h.dvd
    (isAtkinLehnerMatrix_atkinLiMatrix h) k f.toCuspForm)).coeff 1

/-- Defining equation for {name}`atkinLehnerPseudoEigenvalue`: it is $`(\sqrt{Q})^{2 - k}` times the
first Fourier coefficient of the slash of {lean}`f` by the Atkin–Li matrix. -/
theorem atkinLehnerPseudoEigenvalue_def (f : Newform N k) (h : Q ∥ N) :
    f.atkinLehnerPseudoEigenvalue h =
      atkinLehnerNormalizer Q k * (qExpansion 1 (atkinLehnerOperatorGamma1Cusp h.pos h.dvd
        (isAtkinLehnerMatrix_atkinLiMatrix h) k f.toCuspForm)).coeff 1 := (rfl)

/-- *$`\mathcal{W}_Q f = \lambda_Q(f) \cdot g`*: the normalized slash of a newform by the Atkin–Li
matrix is its pseudo-eigenvalue times the transported newform. -/
theorem smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul
    (f : Newform N k) (h : Q ∥ N) :
    atkinLehnerNormalizer Q k • atkinLehnerOperatorGamma1Cusp h.pos h.dvd
        (isAtkinLehnerMatrix_atkinLiMatrix h) k f.toCuspForm =
      f.atkinLehnerPseudoEigenvalue h • (f.atkinLehnerTransform h).toCuspForm :=
  f.atkinLehnerNormalizer_smul_atkinLehnerOperatorGamma1Cusp_eq_smul h _

/-- A scalar {lean}`c` with $`\mathcal{W}_Q f = c \cdot g` is the pseudo-eigenvalue. -/
theorem atkinLehnerPseudoEigenvalue_eq_of_atkinLehnerOperatorGamma1Cusp_eq_smul
    (f : Newform N k) (h : Q ∥ N) {c : ℂ}
    (hc : atkinLehnerNormalizer Q k • atkinLehnerOperatorGamma1Cusp h.pos h.dvd
        (isAtkinLehnerMatrix_atkinLiMatrix h) k f.toCuspForm =
      c • (f.atkinLehnerTransform h).toCuspForm) :
    f.atkinLehnerPseudoEigenvalue h = c :=
  smul_left_injective ℂ (f.atkinLehnerTransform h).ne_zero
    ((f.smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul
      h).symm.trans hc)

/-- The pseudo-eigenvalue is nonzero, $`\mathcal{W}_Q` being injective. -/
theorem atkinLehnerPseudoEigenvalue_ne_zero (f : Newform N k) (h : Q ∥ N) :
    f.atkinLehnerPseudoEigenvalue h ≠ 0 :=
  mul_ne_zero (atkinLehnerNormalizer_ne_zero h.ne_zero k)
    (f.qExpansion_coeff_one_atkinLehnerOperatorGamma1Cusp_ne_zero h.pos h.dvd _)

/-- *The product law of Atkin and Li*: if the nebentypus of {lean}`f` is $`\chi_Q \cdot \chi_{N/Q}`
along $`N = Q \cdot (N / Q)`, then
$`\lambda_Q(f) \cdot \lambda_Q(g) = \chi_Q(-1) \chi_{N/Q}(Q)^{-1}`, where $`g` is the transported
newform. Indeed $`\mathcal{W}_Q g = \lambda_Q(g) \cdot f` because transporting twice returns
{lean}`f`, so both sides are the constant by which $`\mathcal{W}_Q \circ \mathcal{W}_Q` acts on
{lean}`f`. -/
theorem atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform_of_χ_eq_mul
    (f : Newform N k) (h : Q ∥ N) (ψ : (ZMod Q)ˣ →* ℂˣ) (φ : (ZMod (N / Q))ˣ →* ℂˣ)
    (hχ : f.χ = ψ.comp (ZMod.unitsMap h.dvd) *
      φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd))) :
    f.atkinLehnerPseudoEigenvalue h * (f.atkinLehnerTransform h).atkinLehnerPseudoEigenvalue h =
      ↑(ψ (-1) * (φ (ZMod.unitOfCoprime Q h.coprime))⁻¹) := by
  have hf := f.smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul h
  have hg := smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul
    (f.atkinLehnerTransform h) h
  rw [atkinLehnerTransform_atkinLehnerTransform] at hg
  -- apply `𝒲_Q` to `𝒲_Q f = λ_Q(f) • g` and compare with the square of `𝒲_Q`
  have key : (↑(ψ (-1) * (φ (ZMod.unitOfCoprime Q h.coprime))⁻¹) : ℂ) • f.toCuspForm =
      (f.atkinLehnerPseudoEigenvalue h * (f.atkinLehnerTransform h).atkinLehnerPseudoEigenvalue h) •
        f.toCuspForm := by
    rw [← atkinLehnerNormalizer_sq_smul_atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp
        h.pos h.dvd (isAtkinLehnerMatrix_atkinLiMatrix h) (intCast_atkinLiMatrix_one_one h) ψ φ
        (hχ ▸ f.mem_charSpace),
      pow_two, ← smul_smul, ← map_smul, hf, map_smul, smul_comm (atkinLehnerNormalizer Q k), hg,
      smul_smul]
  exact (smul_left_injective ℂ f.ne_zero key).symm

/-- *The product law of Atkin and Li, for an arbitrary nebentypus*:
$`\lambda_Q(f) \cdot \lambda_Q(g)` is $`\chi(u) \chi(v)^{-1}`, where the CRT units $`u` and $`v`
have components $`(-1, 1)` and $`(1, Q)` modulo {lean}`Q` and modulo $`N / Q`. These are the values
$`\chi_Q(-1)` and $`\chi_{N/Q}(Q)` of the two factors of the canonical splitting of $`\chi` along
$`N = Q \cdot (N / Q)` ({name}`TauCeti.Nat.IsExactDivisor.eq_mul_comp_unitsMap`). -/
theorem atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform
    (f : Newform N k) (h : Q ∥ N) :
    f.atkinLehnerPseudoEigenvalue h * (f.atkinLehnerTransform h).atkinLehnerPseudoEigenvalue h =
      ↑(f.χ (h.unitsEquivProd.symm (-1, 1)) *
        (f.χ (h.unitsEquivProd.symm (1, ZMod.unitOfCoprime Q h.coprime)))⁻¹) :=
  f.atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform_of_χ_eq_mul
    h _ _ (h.eq_mul_comp_unitsMap f.χ)

/-- *The norm identity* $`|\lambda_Q(f)|^2 \langle g, g \rangle = \langle f, f \rangle`, for $`g`
the transported newform: the normalized operator $`\mathcal{W}_Q` preserves the Petersson product.
-/
theorem sq_norm_atkinLehnerPseudoEigenvalue_mul_peterssonInnerCosets
    (f : Newform N k) (h : Q ∥ N) :
    (‖f.atkinLehnerPseudoEigenvalue h‖ ^ 2 : ℂ) *
        CuspForm.peterssonInnerCosets (f.atkinLehnerTransform h).toCuspForm
          (f.atkinLehnerTransform h).toCuspForm =
      CuspForm.peterssonInnerCosets f.toCuspForm f.toCuspForm := by
  rw [← peterssonInnerCosets_atkinLehnerNormalizer_smul_atkinLehnerOperatorGamma1Cusp h.pos h.dvd
      (isAtkinLehnerMatrix_atkinLiMatrix h) f.toCuspForm f.toCuspForm,
    f.smul_atkinLehnerOperatorGamma1Cusp_eq_atkinLehnerPseudoEigenvalue_smul h,
    CuspForm.peterssonInnerCosets_smul_left, CuspForm.peterssonInnerCosets_smul_right,
    ← mul_assoc, Complex.conj_mul']

/-- *$`|\lambda_Q(f)| = 1` exactly when {lean}`f` and the transported newform $`g` have the same
Petersson norm.* -/
theorem norm_atkinLehnerPseudoEigenvalue_eq_one_iff (f : Newform N k) (h : Q ∥ N) :
    ‖f.atkinLehnerPseudoEigenvalue h‖ = 1 ↔
      CuspForm.peterssonInnerCosets (f.atkinLehnerTransform h).toCuspForm
          (f.atkinLehnerTransform h).toCuspForm =
        CuspForm.peterssonInnerCosets f.toCuspForm f.toCuspForm := by
  have key := f.sq_norm_atkinLehnerPseudoEigenvalue_mul_peterssonInnerCosets h
  have hf : CuspForm.peterssonInnerCosets f.toCuspForm f.toCuspForm ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero _).mp f.ne_zero
  constructor
  · intro h1
    rwa [h1, Complex.ofReal_one, one_pow, one_mul] at key
  · intro heq
    rw [heq] at key
    have hsq : ‖f.atkinLehnerPseudoEigenvalue h‖ ^ 2 = 1 := by
      exact_mod_cast mul_right_cancel₀ hf (key.trans (one_mul _).symm)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- *If the {lean}`Q`-part of the nebentypus is trivial, transport fixes the newform*:
$`\mathcal{W}_Q f` is then a multiple of {lean}`f` itself. Transport changes neither the nebentypus
nor any good eigenvalue, so strong multiplicity one applies. -/
theorem atkinLehnerTransform_eq_self_of_χ_eq_comp_right (f : Newform N k) (h : Q ∥ N)
    (φ : (ZMod (N / Q))ˣ →* ℂˣ) (hχ : f.χ = φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd))) :
    f.atkinLehnerTransform h = f := by
  refine eq_of_forall_prime_eigenvalue_eq ?_ fun p hp hpN ↦ ?_
  · rw [χ_atkinLehnerTransform, hχ]
    ext u
    simp
  · rw [eigenvalue_atkinLehnerTransform f h hp hpN, hχ]
    simp [← Nat.IsExactDivisor.unitsEquivProd_apply_snd h]

/-- *If the {lean}`Q`-part of the nebentypus is trivial, $`\lambda_Q(f)^2 = \chi_{N/Q}(Q)^{-1}`.*
Here $`\mathcal{W}_Q f = \lambda_Q(f) \cdot f`
({name}`atkinLehnerTransform_eq_self_of_χ_eq_comp_right`), so $`\lambda_Q(f)` is a genuine
eigenvalue of $`\mathcal{W}_Q`, and the product law reads $`\lambda_Q(f)^2 = \chi_{N/Q}(Q)^{-1}`. -/
theorem atkinLehnerPseudoEigenvalue_sq_of_χ_eq_comp_right (f : Newform N k) (h : Q ∥ N)
    (φ : (ZMod (N / Q))ˣ →* ℂˣ) (hχ : f.χ = φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd))) :
    f.atkinLehnerPseudoEigenvalue h ^ 2 = ↑(φ (ZMod.unitOfCoprime Q h.coprime))⁻¹ := by
  have key :=
    f.atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform_of_χ_eq_mul
      h 1 φ (by rw [hχ]; ext u; simp)
  rw [atkinLehnerTransform_eq_self_of_χ_eq_comp_right f h φ hχ, ← pow_two] at key
  rw [key]
  simp

/-- *If the nebentypus is trivial away from {lean}`Q`, transport is conjugation*: the transported
newform is the conjugate newform $`f_{\rho}`. Both have nebentypus $`\chi^{-1}` and good eigenvalues
$`\chi(p)^{-1} a_p = \operatorname{conj}(a_p)`, so strong multiplicity one applies. -/
theorem atkinLehnerTransform_eq_conj_of_χ_eq_comp_left (f : Newform N k) (h : Q ∥ N)
    (ψ : (ZMod Q)ˣ →* ℂˣ) (hχ : f.χ = ψ.comp (ZMod.unitsMap h.dvd)) :
    f.atkinLehnerTransform h = f.conj := by
  refine eq_of_forall_prime_eigenvalue_eq ?_ fun p hp hpN ↦ ?_
  · rw [χ_atkinLehnerTransform, χ_conj, hχ]
    ext u
    simp
  · refine (eigenvalue_atkinLehnerTransform f h hp hpN).trans
      (Eq.trans ?_ (eigenvalue_conj f ⟨p, hp.pos⟩ hpN).symm)
    -- the CRT unit `(p, 1)` and `p` itself have the same residue modulo `Q`
    have hu : f.χ (h.unitsEquivProd.symm
        (ZMod.unitOfCoprime p (hpN.coprime_dvd_right h.dvd), 1)) =
          f.χ (ZMod.unitOfCoprime p hpN) := by
      rw [hχ, MonoidHom.comp_apply, MonoidHom.comp_apply,
        ← Nat.IsExactDivisor.unitsEquivProd_apply_fst h, MulEquiv.apply_symm_apply,
        ZMod.unitsMap_unitOfCoprime]
    rw [hu, inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _)]
    exact f.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp hpN

/-! ### The endpoints $`Q = 1` and $`Q = N` -/

/-- *At $`Q = 1` the pseudo-eigenvalue is $`1`*: the Atkin–Li matrix {lean}`atkinLiMatrix N 1` lies
in $`\Gamma_1(N)`, so $`\mathcal{W}_1` is the identity on $`S_k(\Gamma_1(N))` and $`\lambda_1(f)` is
the first Fourier coefficient of {lean}`f`. -/
@[simp]
theorem atkinLehnerPseudoEigenvalue_one (f : Newform N k) (h : 1 ∥ N) :
    f.atkinLehnerPseudoEigenvalue h = 1 := by
  have hW := isAtkinLehnerMatrix_atkinLiMatrix h
  let γ : SL(2, ℤ) := ⟨atkinLiMatrix N 1, by simpa using hW.det_eq⟩
  have hγ : γ ∈ Gamma1 N := by
    rw [Gamma1_mem]
    refine ⟨by simp [γ, atkinLiMatrix_def], ?_, by simp [γ, atkinLiMatrix_def]⟩
    have h11 := intCast_atkinLiMatrix_one_one h
    rw [Nat.div_one] at h11
    exact h11
  have hf : atkinLehnerOperatorGamma1Cusp h.pos h.dvd hW k f.toCuspForm = f.toCuspForm := by
    have hGL : atkinLehnerGL h.pos hW = mapGL ℝ γ := by
      refine Units.ext ?_
      rw [coe_atkinLehnerGL, mapGL_coe_matrix]
      rfl
    apply DFunLike.coe_injective
    rw [coe_atkinLehnerOperatorGamma1Cusp, hGL,
      SlashInvariantFormClass.slash_action_eq _ _ (Subgroup.mem_map_of_mem _ hγ)]
  rw [atkinLehnerPseudoEigenvalue_def, hf, atkinLehnerNormalizer_one, qExpansion_coeff_one,
    mul_one]

/-- *At $`Q = N` transport is conjugation*: the Fricke matrix is an Atkin–Lehner matrix for
{lean}`N`, and the normalized Fricke operator sends {lean}`f` to a multiple of the conjugate newform
$`f_{\rho}`. -/
@[simp]
theorem atkinLehnerTransform_self (f : Newform N k) (h : N ∥ N) :
    f.atkinLehnerTransform h = f.conj := by
  refine (f.atkinLehnerTransform_eq_iff f.conj h isAtkinLehnerMatrix_fricke).mpr
    ⟨(atkinLehnerNormalizer N k)⁻¹ * f.frickePseudoEigenvalue, ?_⟩
  rw [atkinLehnerOperatorGamma1Cusp_fricke, mul_smul,
    ← f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul,
    normalizedFrickeOperatorCusp_def, LinearMap.smul_apply,
    inv_smul_smul₀ (atkinLehnerNormalizer_ne_zero h.ne_zero k)]

/-- *At $`Q = N` the pseudo-eigenvalue is $`\chi(-1)` times the Fricke pseudo-eigenvalue*: the
Atkin–Li matrix {lean}`atkinLiMatrix N N` is $`\gamma W_N` for the Fricke matrix $`W_N` and a matrix
$`\gamma \in \Gamma_0(N)` with lower-right entry $`-1` modulo {lean}`N`, so $`\mathcal{W}_N f`
computed with the Atkin–Li matrix is $`\chi(-1)` times the normalized Fricke operator applied to
{lean}`f`. -/
@[simp]
theorem atkinLehnerPseudoEigenvalue_self (f : Newform N k) (h : N ∥ N) :
    f.atkinLehnerPseudoEigenvalue h = f.χ (-1) * f.frickePseudoEigenvalue := by
  have hbez : (1 : ℤ) = N * Nat.gcdA N (N / N) + Nat.gcdB N (N / N) := by
    have := Nat.gcd_eq_gcd_ab N (N / N)
    have hNN : ((N / N : ℕ) : ℤ) = 1 := by rw [Nat.div_self h.pos, Nat.cast_one]
    rwa [h.coprime, Nat.cast_one, hNN, one_mul] at this
  let γ : SL(2, ℤ) := .mk !![-1, 1; -N * Nat.gcdA N (N / N), -Nat.gcdB N (N / N)] (by
    rw [Matrix.det_fin_two_of]
    linear_combination -hbez)
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [γ]
  have hd : (Gamma0Map N).toHomUnits ⟨γ, hγ⟩ = -1 := by
    refine Units.ext ?_
    rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    have : (Nat.gcdB N (N / N) : ℤ) = 1 - N * Nat.gcdA N (N / N) := by linear_combination -hbez
    simp [γ, this]
  have hM : atkinLiMatrix N N = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; (N : ℤ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ, atkinLiMatrix_def, Matrix.mul_apply, mul_comm]
  -- the Atkin–Li slash is `χ(-1)` times the Fricke slash
  have key : ∀ {M : Matrix (Fin 2) (Fin 2) ℤ} (hM' : IsAtkinLehnerMatrix N N M),
      M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; (N : ℤ), 0] →
      atkinLehnerOperatorGamma1Cusp h.pos h.dvd hM' k f.toCuspForm =
        (f.χ (-1) : ℂ) • frickeOperatorCusp k f.toCuspForm := by
    rintro M hM' rfl
    rw [atkinLehnerOperatorGamma1Cusp_mul_left_of_mem_cuspFormCharSpace h.pos h.dvd
      isAtkinLehnerMatrix_fricke hγ f.mem_charSpace, hd, atkinLehnerOperatorGamma1Cusp_fricke]
  refine f.atkinLehnerPseudoEigenvalue_eq_of_atkinLehnerOperatorGamma1Cusp_eq_smul h ?_
  rw [key _ hM, atkinLehnerTransform_self, smul_comm, ← LinearMap.smul_apply,
    ← normalizedFrickeOperatorCusp_def,
    f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul, smul_smul]

/-! ### Modulus one at general nebentypus -/

/-- Atkin–Lehner transport preserves the conductor of the nebentypus. -/
theorem conductor_dirichletLift_atkinLehnerTransform (f : Newform N k) (h : Q ∥ N) :
    (f.atkinLehnerTransform h).dirichletLift.conductor = f.dirichletLift.conductor := by
  let ψ₀ : (ZMod Q)ˣ →* ℂˣ :=
    (f.χ.comp h.unitsEquivProd.symm.toMonoidHom).comp
      (MonoidHom.inl (ZMod Q)ˣ (ZMod (N / Q))ˣ)
  let φ₀ : (ZMod (N / Q))ˣ →* ℂˣ :=
    (f.χ.comp h.unitsEquivProd.symm.toMonoidHom).comp
      (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ)
  let ψ : DirichletCharacter ℂ N :=
    DirichletCharacter.changeLevel h.dvd (MulChar.ofUnitHom ψ₀ : DirichletCharacter ℂ Q)
  let φ : DirichletCharacter ℂ N :=
    DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd h.dvd)
      (MulChar.ofUnitHom φ₀ : DirichletCharacter ℂ (N / Q))
  have hχ : f.χ = ψ₀.comp (ZMod.unitsMap h.dvd) *
      φ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd)) := h.eq_mul_comp_unitsMap f.χ
  have hf : f.dirichletLift = ψ * φ :=
    f.dirichletLift_eq_changeLevel_mul_of_χ_eq_mul _ _ ψ₀ φ₀ hχ
  have hχg : (f.atkinLehnerTransform h).χ = ψ₀⁻¹.comp (ZMod.unitsMap h.dvd) *
      φ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd)) := by
    rw [χ_atkinLehnerTransform, hχ]
    exact h.comp_unitsInvPart ψ₀ φ₀
  have hg : (f.atkinLehnerTransform h).dirichletLift = ψ⁻¹ * φ := by
    simpa only [ψ, φ, MulChar.ofUnitHom_eq, ← MulChar.mulEquivToUnitHom_symm_apply, map_inv]
      using (f.atkinLehnerTransform h).dirichletLift_eq_changeLevel_mul_of_χ_eq_mul _ _ _ _ hχg
  have hcop : ψ.conductor.Coprime φ.conductor := by
    have hψ : ψ.conductor ∣ Q := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact DirichletCharacter.conductor_dvd_level _
    have hφ : φ.conductor ∣ N / Q := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact DirichletCharacter.conductor_dvd_level _
    exact (h.coprime.coprime_dvd_left hψ).coprime_dvd_right hφ
  have hcop_inv : ψ⁻¹.conductor.Coprime φ.conductor := by
    rwa [DirichletCharacter.conductor_inv]
  rw [hg, hf, DirichletCharacter.conductor_mul_of_coprime hcop_inv,
    DirichletCharacter.conductor_mul_of_coprime hcop, DirichletCharacter.conductor_inv]

/-- At a bad prime $`p \mid N`, Atkin–Lehner transport preserves $`|a_p(f)|`, by Li's bad-prime
classification and conductor preservation. -/
private theorem norm_qExpansion_coeff_prime_atkinLehnerTransform_of_dvd (f : Newform N k)
    (h : Q ∥ N) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    ‖(qExpansion 1 (f.atkinLehnerTransform h).toCuspForm).coeff p‖ =
      ‖(qExpansion 1 f.toCuspForm).coeff p‖ := by
  let g := f.atkinLehnerTransform h
  have hcond : g.dirichletLift.conductor = f.dirichletLift.conductor :=
    f.conductor_dirichletLift_atkinLehnerTransform h
  have hpos : 0 < N.factorization p := hp.factorization_pos_of_dvd (NeZero.ne N) hpN
  have hle : f.dirichletLift.conductor.factorization p ≤ N.factorization p :=
    (Nat.factorization_le_iff_dvd f.dirichletLift.conductor_ne_zero (NeZero.ne N)).mpr
      f.dirichletLift.conductor_dvd_level p
  rcases hle.lt_or_eq with hc | hc
  · by_cases hN : N.factorization p = 1
    · have hcf : f.dirichletLift.conductor.factorization p = 0 := by omega
      have hcg : g.dirichletLift.conductor.factorization p = 0 := by rwa [hcond]
      have hsqf := f.qExpansion_coeff_prime_sq_of_factorization_eq_one hp hN hcf
      have hsqg := g.qExpansion_coeff_prime_sq_of_factorization_eq_one hp hN hcg
      have hnorm_ptp : ∀ χ : DirichletCharacter ℂ N,
          ‖primeToPart p χ (p : ZMod (ordCompl[p] χ.conductor))‖ = 1 := fun χ ↦ by
        have hu := ZMod.coe_unitOfCoprime p (Nat.coprime_ordCompl hp χ.conductor_ne_zero)
        rw [← hu]
        exact DirichletCharacter.unit_norm_eq_one (primeToPart p χ) _
      have hsq : ‖(qExpansion 1 g.toCuspForm).coeff p‖ ^ 2 =
          ‖(qExpansion 1 f.toCuspForm).coeff p‖ ^ 2 := by
        rw [← norm_pow, ← norm_pow, hsqg, hsqf, norm_mul, norm_mul,
          hnorm_ptp g.dirichletLift, hnorm_ptp f.dirichletLift]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    · have hN2 : 2 ≤ N.factorization p := by omega
      have hcg : g.dirichletLift.conductor.factorization p < N.factorization p := by
        rwa [hcond]
      rw [g.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp hN2 hcg,
        f.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp hN2 hc]
  · have hcg : g.dirichletLift.conductor.factorization p = N.factorization p := by rwa [hcond]
    rw [g.norm_qExpansion_coeff_prime_of_factorization_conductor_eq hp hpN hcg,
      f.norm_qExpansion_coeff_prime_of_factorization_conductor_eq hp hpN hc]

/-- Atkin–Lehner transport preserves the norm of every Fourier coefficient. -/
theorem norm_qExpansion_coeff_atkinLehnerTransform (f : Newform N k) (h : Q ∥ N) (n : ℕ) :
    ‖(qExpansion 1 (f.atkinLehnerTransform h).toCuspForm).coeff n‖ =
      ‖(qExpansion 1 f.toCuspForm).coeff n‖ := by
  let g := f.atkinLehnerTransform h
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    rw [CuspFormClass.qExpansion_coeff_zero g.toCuspForm one_pos
        (one_mem_strictPeriods_Gamma1_map N),
      CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
        (one_mem_strictPeriods_Gamma1_map N)]
  | one =>
    rw [g.qExpansion_coeff_one, f.qExpansion_coeff_one]
  | prime_pow p r hp _ =>
    by_cases hpN : p ∣ N
    · have hpf : p ∈ f.badPrimes := f.mem_badPrimes_iff_dvd.mpr ⟨hp, hpN⟩
      have hpg : p ∈ g.badPrimes := g.mem_badPrimes_iff_dvd.mpr ⟨hp, hpN⟩
      rw [g.qExpansion_coeff_prime_pow_of_mem_badPrimes hpg r,
        f.qExpansion_coeff_prime_pow_of_mem_badPrimes hpf r, norm_pow, norm_pow,
        f.norm_qExpansion_coeff_prime_atkinLehnerTransform_of_dvd h hp hpN]
    · have hcop : p.Coprime N := hp.coprime_iff_not_dvd.mpr hpN
      rw [f.qExpansion_coeff_prime_pow_atkinLehnerTransform h hp hcop r, norm_mul, norm_pow,
        norm_inv]
      have hnorm : ‖(f.χ (h.unitsEquivProd.symm
          (ZMod.unitOfCoprime p (hcop.coprime_dvd_right h.dvd), 1)) : ℂ)‖ = 1 := by
        simpa [dirichletLift_def] using DirichletCharacter.unit_norm_eq_one f.dirichletLift
          (h.unitsEquivProd.symm (ZMod.unitOfCoprime p (hcop.coprime_dvd_right h.dvd), 1))
      rw [hnorm, inv_one, one_pow, one_mul]
  | coprime m n _ _ hmn ihm ihn =>
    have hmg := g.toEigenform.qExpansion_coeff_mul g.toEigenform_qExpansion_coeff_one hmn
    have hmf := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hmn
    simp only [toEigenform_toCuspForm] at hmg hmf
    rw [hmg, hmf, norm_mul, norm_mul, ihm, ihn]

/-- A newform and its Atkin–Lehner transform have the same Petersson self-pairing. -/
theorem peterssonInnerCosets_atkinLehnerTransform (f : Newform N k) (h : Q ∥ N) :
    CuspForm.peterssonInnerCosets (f.atkinLehnerTransform h).toCuspForm
        (f.atkinLehnerTransform h).toCuspForm =
      CuspForm.peterssonInnerCosets f.toCuspForm f.toCuspForm :=
  CuspForm.peterssonInnerCosets_self_eq_of_norm_qExpansion_coeff_eq
    (f.atkinLehnerTransform h).mem_charSpace f.mem_charSpace
    (f.norm_qExpansion_coeff_atkinLehnerTransform h)

/-- *The Atkin–Li pseudo-eigenvalue has modulus $`1`*, for an arbitrary nebentypus
(Atkin–Li, Theorem 1.1; Miyake, Theorem 4.6.16). -/
theorem norm_atkinLehnerPseudoEigenvalue (f : Newform N k) (h : Q ∥ N) :
    ‖f.atkinLehnerPseudoEigenvalue h‖ = 1 :=
  (f.norm_atkinLehnerPseudoEigenvalue_eq_one_iff h).mpr
    (f.peterssonInnerCosets_atkinLehnerTransform h)

/-- *The pseudo-eigenvalue of the transported newform*:
$`\lambda_Q(g) = \chi_Q(-1) \chi_{N/Q}(Q)^{-1} \cdot \operatorname{conj}(\lambda_Q(f))`. Since
$`|\lambda_Q(f)| = 1`, the inverse of $`\lambda_Q(f)` is its complex conjugate. -/
theorem atkinLehnerPseudoEigenvalue_atkinLehnerTransform (f : Newform N k) (h : Q ∥ N) :
    (f.atkinLehnerTransform h).atkinLehnerPseudoEigenvalue h =
      ↑(f.χ (h.unitsEquivProd.symm (-1, 1)) *
        (f.χ (h.unitsEquivProd.symm (1, ZMod.unitOfCoprime Q h.coprime)))⁻¹) *
        starRingEnd ℂ (f.atkinLehnerPseudoEigenvalue h) := by
  have hnorm : starRingEnd ℂ (f.atkinLehnerPseudoEigenvalue h) *
      f.atkinLehnerPseudoEigenvalue h = 1 := by
    rw [mul_comm, Complex.mul_conj', f.norm_atkinLehnerPseudoEigenvalue h, Complex.ofReal_one,
      one_pow]
  linear_combination -((f.atkinLehnerTransform h).atkinLehnerPseudoEigenvalue h) * hnorm +
    starRingEnd ℂ (f.atkinLehnerPseudoEigenvalue h) *
      f.atkinLehnerPseudoEigenvalue_mul_atkinLehnerPseudoEigenvalue_atkinLehnerTransform h

end HeckeRing.GL2.Newform

/-! ### Checks -/

/-- At `N = 12` the exact divisors are `1, 3, 4, 12`; `Q = 2` is excluded, since
`gcd(2, 12 / 2) = 2`. -/
example : (Nat.divisors 12).filter (· ∥ 12) = {1, 3, 4, 12} ∧ ¬ 2 ∥ 12 := by
  decide
