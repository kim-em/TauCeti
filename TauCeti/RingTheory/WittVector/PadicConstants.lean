/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Ideal.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-adic and finite constants in Witt vectors

Let $`k` be a domain of characteristic $`p` (for instance a field). The inclusion
$`\mathbb{F}_p \subseteq k` induces a ring homomorphism
$`\iota_k : \mathbb{Z}_p \cong W(\mathbb{F}_p) \to W(k)`, the _$`p`-adic constants_ of $`W(k)`. It
is injective, natural in $`k`, and its image is exactly the subring of Witt vectors fixed by the
Witt-vector Frobenius $`\sigma`: since $`\sigma` raises every Witt coordinate to its $`p`-th power,
$`\sigma x = x` says that every coordinate of $`x` is a root of $`X^p - X`, that is, lies in
$`\mathbb{F}_p`.

For every ring $`k` of characteristic $`p`, reduction gives canonical finite constants
$`\mathbb{Z}/p^n \to W(k)/p^n`. This map is injective because the $`p`-adic constants reflect
divisibility by $`p^n`, and its image is fixed by the induced Witt Frobenius.

As an application, if a matrix $`T` over $`W(k)` is conjugate to $`\sigma(T)` over some faithful
$`W(k)`-algebra $`L` (for instance $`L = W(k)[1/p]`), then its characteristic polynomial is fixed by
$`\sigma` coefficientwise and so descends to a unique monic polynomial over $`\mathbb{Z}_p` of the
same degree. For a Dieudonné module over $`\mathbb{F}_{p^a}` that is free over
$`W(\mathbb{F}_{p^a})`, the matrix $`T` of the linear map $`F^a` satisfies this hypothesis with $`B`
the matrix of $`F`, so the characteristic polynomial of $`F^a` has coefficients in $`\mathbb{Z}_p`.

## Main definitions and results

* {forward}`TauCeti.WittVector.padicConstants` of $`p` and $`k`: the homomorphism
  $`\iota_k : \mathbb{Z}_p \to W(k)`, with
  {forward}`TauCeti.WittVector.padicConstants_injective`, uniqueness
  ({forward}`TauCeti.WittVector.ringHom_eq_padicConstants`,
  {forward}`TauCeti.WittVector.algebraMap_eq_padicConstants`), naturality
  {forward}`TauCeti.WittVector.map_padicConstants` and the identification
  {forward}`TauCeti.WittVector.padicConstants_zmod` of $`\iota_{\mathbb{F}_p}` with
  $`W(\mathbb{F}_p) \cong \mathbb{Z}_p`.
* {forward}`TauCeti.WittVector.frobeniusSubId`: the $`\mathbb{Z}_p`-linear endomorphism
  $`\varphi - id` on $`W(k)`.
* {forward}`TauCeti.WittVector.constantsMod`: the canonical finite constants
  $`\mathbb{Z}/p^n \to W(k)/p^n`, with reduction formula
  {forward}`TauCeti.WittVector.constantsMod_toZModPow` and Frobenius invariance
  {forward}`TauCeti.WittVector.frobeniusMod_constantsMod`.
* {forward}`TauCeti.WittVector.padicConstants_mem_span_pow_iff`: the $`p`-adic constants reflect
  divisibility by $`p^n`, yielding {forward}`TauCeti.WittVector.constantsMod_injective`.
* {forward}`TauCeti.WittVector.toZModPow_equiv`: reducing
  $`\operatorname{equiv}(p, x) \in \mathbb{Z}_p` modulo $`p^n` is truncating $`x` to length $`n`.
* {forward}`TauCeti.WittVector.truncate_padicConstants_eq_iff`: two $`p`-adic constants agree at
  length $`n` exactly when they agree modulo $`p^n` in $`\mathbb{Z}_p`.
* {forward}`TauCeti.WittVector.frobenius_eq_self_iff` and
  {forward}`TauCeti.WittVector.range_padicConstants`: the Frobenius-fixed Witt vectors are exactly
  the $`p`-adic constants.
* {forward}`TauCeti.WittVector.map_frobenius_eq_self_iff_mem_lifts`: the same for polynomials.
* {forward}`TauCeti.WittVector.exists_padic_charpoly`: the characteristic polynomial of a matrix
  that is $`\sigma`-conjugation invariant over a faithful $`W(k)`-algebra descends uniquely to a
  monic polynomial over $`\mathbb{Z}_p` of the same degree.

## References

* R. Lipnowski and J. Tsimerman, _How large is A_g(𝔽_q)?_, Duke Math. J. 167 (2018),
  arXiv:1511.02212, §§2–3: the Dieudonné modules with $`W(\mathbb{F}_q)`-coefficients in which these
  statements are used.
-/

public section

noncomputable section

open scoped Polynomial

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]

local notation "𝕎" => _root_.WittVector p

/-- The _{lean}`p`-adic constants_ $`\iota_k \colon \mathbb{Z}_p \to W(k)` (a ring homomorphism) of
the Witt vectors of a ring {lean}`k` of characteristic {lean}`p`: the identification
$`\mathbb{Z}_p \cong W(\mathbb{F}_p)` followed by the map of Witt vectors induced by
$`\mathbb{F}_p \to k`. -/
def padicConstants : ℤ_[p] →+* 𝕎 k :=
  (map (ZMod.castHom dvd_rfl k)).comp (equiv p).symm.toRingHom

variable {p k}

/-- The {lean}`p`-adic constant of {lean}`z` is the image under $`W(\mathbb{F}_p \to k)` of the Witt
vector over $`\mathbb{F}_p` corresponding to {lean}`z`. -/
theorem padicConstants_apply (z : ℤ_[p]) :
    padicConstants p k z = map (ZMod.castHom dvd_rfl k) ((equiv p).symm z) := by
  rw [padicConstants, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- The {lean}`p`-adic constants of $`W(\mathbb{F}_p)` are the identification
$`\mathbb{Z}_p \cong W(\mathbb{F}_p)` itself. -/
@[simp]
theorem padicConstants_zmod (z : ℤ_[p]) : padicConstants p (ZMod p) z = (equiv p).symm z := by
  rw [padicConstants_apply, RingHom.ext_zmod (ZMod.castHom dvd_rfl (ZMod p)) (RingHom.id _), map_id,
    RingHom.id_apply]

/-- The {lean}`p`-adic constants are natural in the ring of coefficients. -/
@[simp]
theorem map_padicConstants {k' : Type*} [CommRing k'] [CharP k' p] (f : k →+* k')
    (z : ℤ_[p]) : map f (padicConstants p k z) = padicConstants p k' z := by
  refine ext fun n ↦ ?_
  simp only [padicConstants_apply, map_coeff]
  rw [← RingHom.comp_apply, RingHom.ext_zmod (f.comp (ZMod.castHom dvd_rfl k))
    (ZMod.castHom dvd_rfl k')]

/-- The {lean}`p`-adic constants of a nontrivial ring of characteristic {lean}`p` are injective. -/
theorem padicConstants_injective [Nontrivial k] :
    Function.Injective (padicConstants p k) :=
  fun _ _ h ↦ (equiv p).symm.injective <| map_injective _ (ZMod.castHom dvd_rfl k).injective <| by
    simpa only [padicConstants_apply] using h

/-- The image of the {lean}`p`-adic constants consists of the Witt vectors all of whose coordinates
lie in the prime subring $`\mathbb{F}_p`. -/
theorem range_padicConstants_eq_range_map :
    Set.range (padicConstants p k) = Set.range (map (ZMod.castHom dvd_rfl k)) := by
  rw [← (equiv p).symm.surjective.range_comp]
  exact congrArg Set.range (funext padicConstants_apply)

/-- The {lean}`p`-adic constants are fixed by the Witt-vector Frobenius. -/
@[simp]
theorem frobenius_padicConstants (z : ℤ_[p]) :
    frobenius (padicConstants p k z) = padicConstants p k z := by
  rw [frobenius_eq_self_iff_forall_coeff]
  intro n
  rw [padicConstants_apply, map_coeff, ← map_pow, ZMod.pow_card]

/-- $`W(k)` is {lean}`p`-adically separated for any commutative ring {lean}`k` of characteristic
{lean}`p`. -/
instance isHausdorff_span_p : IsHausdorff (Ideal.span {(p : 𝕎 k)}) (𝕎 k) where
  haus' x hx := by
    ext n
    have hmem : x ∈ Ideal.span {(p : 𝕎 k)} ^ (n + 1) := by
      simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx (n + 1)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨u, rfl⟩ := hmem
    rw [mul_comm, zero_coeff]
    exact mul_pow_charP_coeff_zero u (Nat.lt_succ_self n)

/-- Any ring homomorphism from $`\mathbb{Z}_p` to $`W(k)` equals {lean}`padicConstants p k`. -/
theorem ringHom_eq_padicConstants (f : ℤ_[p] →+* 𝕎 k) : f = padicConstants p k :=
  PadicInt.ringHom_eq_of_isHausdorff f (padicConstants p k)

/-- Every $`\mathbb{Z}_p`-algebra structure on $`W(k)` has structure map equal to
{lean}`padicConstants p k`. -/
@[simp]
theorem algebraMap_eq_padicConstants [Algebra ℤ_[p] (𝕎 k)] :
    algebraMap ℤ_[p] (𝕎 k) = padicConstants p k :=
  ringHom_eq_padicConstants (algebraMap ℤ_[p] (𝕎 k))

/-- The $`\mathbb{Z}_p`-linear endomorphism $`\varphi - id` on $`W(k)`. -/
def frobeniusSubId (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [Algebra ℤ_[p] (_root_.WittVector p k)] :
    Module.End ℤ_[p] (_root_.WittVector p k) :=
  (_root_.WittVector.frobeniusAlgHom (R := ℤ_[p]) (K := k) fun z ↦ by
    rw [algebraMap_eq_padicConstants, frobenius_padicConstants]).toLinearMap - LinearMap.id

@[simp]
theorem frobeniusSubId_apply [Algebra ℤ_[p] (𝕎 k)] (w : 𝕎 k) :
    frobeniusSubId p k w = _root_.WittVector.frobenius w - w := by
  simp [frobeniusSubId]

section FiniteConstants

variable (p k)

local notation "W" => _root_.WittVector p k

/-- The canonical finite constants $`\mathbb{Z}/p^n \to W(k)/p^n`, obtained by reducing the p-adic
constants. This definition also applies to $`n = 0`. -/
def constantsMod (n : ℕ) : ZMod (p ^ n) →+* W ⧸ Ideal.span {(p : W) ^ n} :=
  (Ideal.Quotient.lift (RingHom.ker (PadicInt.toZModPow n))
    ((Ideal.Quotient.mk _).comp (padicConstants p k)) <| by
      intro z hz
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hz
      simpa only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, map_pow, map_natCast] using
        map_dvd (padicConstants p k) hz).comp
    (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (PadicInt.toZModPow n))).symm.toRingHom

/-- Finite constants commute with reduction of p-adic integers. -/
@[simp]
theorem constantsMod_toZModPow (n : ℕ) (z : ℤ_[p]) :
    constantsMod p k n (PadicInt.toZModPow n z) =
      Ideal.Quotient.mk _ (padicConstants p k z) := by
  simp [constantsMod, RingHom.quotientKerEquivOfSurjective_symm_apply,
    Ideal.Quotient.lift_mk]

/-- Frobenius fixes the canonical finite constants. -/
@[simp]
theorem frobeniusMod_constantsMod (n : ℕ) (z : ZMod (p ^ n)) :
    frobeniusMod p k n (constantsMod p k n z) = constantsMod p k n z := by
  obtain ⟨z, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) z
  simp

variable {p k}

/-- A p-adic constant is divisible by $`p^n` in $`W(k)` exactly when it is divisible by $`p^n`
in $`\mathbb{Z}_p`. -/
theorem padicConstants_mem_span_pow_iff (n : ℕ) (z : ℤ_[p]) :
    padicConstants p k z ∈ Ideal.span {(p : W) ^ n} ↔
      z ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  constructor
  · intro hz
    have he : (equiv p).symm z ∈ Ideal.span {(p : _root_.WittVector p (ZMod p)) ^ n} := by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
      rw [mem_span_p_pow_iff_le_coeff_eq_zero]
      intro i hi
      apply (ZMod.castHom dvd_rfl k).injective
      have hz := mul_pow_charP_coeff_zero u hi
      rw [hu] at hz
      simpa only [padicConstants_apply, map_coeff, map_zero] using hz
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp he
    rw [Ideal.mem_span_singleton]
    exact ⟨equiv p y, by simpa using congrArg (equiv p) hy⟩
  · intro hz
    simpa only [Ideal.mem_span_singleton, map_pow, map_natCast] using
      map_dvd (padicConstants p k) (Ideal.mem_span_singleton.mp hz)

omit [CharP k p] in
/-- Reducing the {lean}`p`-adic integer of a Witt vector over $`\mathbb{F}_p` modulo $`p^n` is the
same as truncating the Witt vector to length {lean}`n`, read in {lean}`ZMod (p ^ n)`. -/
theorem toZModPow_equiv (n : ℕ) (x : 𝕎 (ZMod p)) :
    PadicInt.toZModPow n (equiv p x) =
      (TruncatedWittVector.zmodEquivTrunc p n).symm (truncate n x) := by
  -- `equiv p` is `toPadicInt p = PadicInt.lift (toZModPow_compat p)`, and `toZModPow p n` is
  -- `(zmodEquivTrunc p n).symm` composed with `truncate n`.
  simp only [equiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [toPadicInt, ← RingHom.comp_apply, PadicInt.lift_spec, toZModPow, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- Two {lean}`p`-adic constants of a ring of characteristic {lean}`p` agree at length {lean}`n`
exactly when the {lean}`p`-adic integers agree modulo $`p^n`. -/
theorem truncate_padicConstants_eq_iff (n : ℕ) {z z' : ℤ_[p]} :
    truncate n (padicConstants p k z) = truncate n (padicConstants p k z') ↔
      PadicInt.toZModPow n z = PadicInt.toZModPow n z' := by
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have key (w : ℤ_[p]) : PadicInt.toZModPow n w =
      (TruncatedWittVector.zmodEquivTrunc p n).symm (truncate n ((equiv p).symm w)) := by
    rw [← toZModPow_equiv, RingEquiv.apply_symm_apply]
  simp only [key, (TruncatedWittVector.zmodEquivTrunc p n).symm.injective.eq_iff,
    padicConstants_apply, ← TruncatedWittVector.map_wittVector_truncate,
    (TruncatedWittVector.map_injective n _ (ZMod.castHom dvd_rfl k).injective).eq_iff]

/-- Over a ring of characteristic {lean}`p`, the finite constants embed in $`W(k)/p^n`. -/
theorem constantsMod_injective (n : ℕ) :
    Function.Injective (constantsMod p k n) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  obtain ⟨z, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) z
  rw [constantsMod_toZModPow, Ideal.Quotient.eq_zero_iff_mem,
    padicConstants_mem_span_pow_iff] at hz
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hz

end FiniteConstants

variable [IsDomain k]

/-- *Frobenius-fixed Witt vectors are the {lean}`p`-adic integers.* Over a domain {lean}`k` of
characteristic {lean}`p`, a Witt vector is fixed by the Witt-vector Frobenius if and only if it is a
{lean}`p`-adic constant. The constant is unique by
{name}`TauCeti.WittVector.padicConstants_injective`. -/
theorem frobenius_eq_self_iff {x : 𝕎 k} :
    frobenius x = x ↔ x ∈ Set.range (padicConstants p k) := by
  let := ZMod.algebra k p
  rw [frobenius_eq_self_iff_forall_coeff, range_padicConstants_eq_range_map, mem_range_map_iff]
  refine forall_congr' fun n ↦ ?_
  have h := FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := ZMod p) (x.coeff n)
  rwa [ZMod.card, RingHom.ext_zmod (algebraMap (ZMod p) k) (ZMod.castHom dvd_rfl k)] at h

/-- Over a domain of characteristic {lean}`p`, the subring of Frobenius-fixed Witt vectors is the
image of the {lean}`p`-adic constants. -/
theorem range_padicConstants :
    (padicConstants p k).range = (frobenius : 𝕎 k →+* 𝕎 k).eqLocus (RingHom.id _) := by
  ext x
  simp [frobenius_eq_self_iff]

/-- A polynomial over $`W(k)` is fixed coefficientwise by the Witt-vector Frobenius if and only if
it comes from a polynomial over $`\mathbb{Z}_p` along the {lean}`p`-adic constants. -/
theorem map_frobenius_eq_self_iff_mem_lifts {f : (𝕎 k)[X]} :
    f.map (frobenius : 𝕎 k →+* 𝕎 k) = f ↔ f ∈ Polynomial.lifts (padicConstants p k) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← frobenius_eq_self_iff, ← Polynomial.coeff_map, h]
  · ext n : 2
    rw [Polynomial.coeff_map]
    exact frobenius_eq_self_iff.mpr (h n)

/-- *The characteristic polynomial of a $`\sigma`-conjugation-invariant matrix descends to
$`\mathbb{Z}_p`.* Let {lean}`k` be a domain of characteristic {lean}`p` and {lean}`L` a faithful
$`W(k)`-algebra (for instance $`W(k)[1/p]`). If a square matrix {lean}`T` over $`W(k)` satisfies
$`T = B \sigma(T) B^{-1}` over {lean}`L` for an invertible matrix {lean}`B`, then its characteristic
polynomial is the image of a unique monic polynomial over $`\mathbb{Z}_p` of degree the size of
{lean}`T`. -/
theorem exists_padic_charpoly {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [CommRing L]
    [Algebra (𝕎 k) L] [FaithfulSMul (𝕎 k) L] {T : Matrix n n (𝕎 k)} {B : (Matrix n n L)ˣ}
    (hT : T.map (algebraMap (𝕎 k) L) =
      B.val * (T.map frobenius).map (algebraMap (𝕎 k) L) * B⁻¹.val) :
    ∃! P : ℤ_[p][X], P.Monic ∧ P.natDegree = Fintype.card n ∧
      P.map (padicConstants p k) = T.charpoly := by
  have hinj := padicConstants_injective (p := p) (k := k)
  have hfix : T.charpoly.map (frobenius : 𝕎 k →+* 𝕎 k) = T.charpoly := by
    rw [← Matrix.charpoly_map]
    exact (Matrix.charpoly_eq_of_map_eq_conj (FaithfulSMul.algebraMap_injective (𝕎 k) L) hT).symm
  obtain ⟨P, hP⟩ :=
    (Polynomial.lifts_iff_set_range _).mp (map_frobenius_eq_self_iff_mem_lifts.mp hfix)
  refine ⟨P, ⟨Polynomial.monic_of_injective hinj (hP ▸ T.charpoly_monic), ?_, hP⟩,
    fun Q hQ ↦ Polynomial.map_injective _ hinj (hQ.2.2.trans hP.symm)⟩
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP, Matrix.charpoly_natDegree_eq_dim]

end TauCeti.WittVector
