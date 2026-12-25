/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Radial
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.PrincipalPower
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke characters of type $`n` on the finite ideles

Let $`K` be a number field. A character $`\psi` of the finite ideles $`\mathbb{A}_{K,f}^x` is a
*Hecke character of type $`n`* ({forward}`MonoidHom.IsHeckeOfType`), for integers $`n_w` indexed by
the infinite places $`w` of $`K`, if its kernel is open and
$`\psi(x) \prod_w (\Phi_w(x) / |\Phi_w(x)|)^n_w = 1` for every $`x \in K^x`, where
$`\Phi_w : K \to \mathbb{C}` is an embedding inducing $`w`: on the principal ideles, $`\psi` is
inverse to the angular character $`\prod_w (\Phi_w / |\Phi_w|)^n_w` at the infinite places.

Such a character is unitary ({forward}`MonoidHom.IsHeckeOfType.norm_eq_one`): $`|\psi|` is trivial
on $`K^x`, and as the kernel of $`\psi` is open, some power of every finite idele has the value of
$`\psi` at a principal one. In particular its Euler coefficients have modulus one
({forward}`MonoidHom.IsHeckeOfType.norm_heckeCoeff`), which is the bound under which the Dirichlet
series of its ideal character converges for $`\operatorname{Re} s > 1`.

## Main definitions

* {forward}`MonoidHom.IsHeckeOfType`: Hecke characters of type $`n` on the finite ideles.

## Main results

* {forward}`MonoidHom.IsHeckeOfType.norm_eq_one`: a Hecke character of type $`n` is unitary.
* {forward}`MonoidHom.IsHeckeOfType.norm_heckeCoeff`: its Euler coefficients have modulus one.
* {forward}`MonoidHom.IsHeckeOfType.pow`: powers of a Hecke character of type $`n` have scaled type.
* {forward}`MonoidHom.IsHeckeOfType.toHeckeCharacter`: the corresponding unitary idele-class
  $`\operatorname{HeckeCharacter}(K)`, with evaluation
  ({forward (full := MonoidHom.IsHeckeOfType.toHeckeCharacter_apply_mk)}`toHeckeCharacter_apply_mk`,
  {forward (full := MonoidHom.IsHeckeOfType.toHeckeCharacter_apply_ofFiniteIdele)}`toHeckeCharacter_apply_ofFiniteIdele`),
  finite part
  ({forward (full := MonoidHom.IsHeckeOfType.finitePart_toHeckeCharacter)}`finitePart_toHeckeCharacter`,
  {forward (full := MonoidHom.IsHeckeOfType.finiteComponent_toHeckeCharacter)}`finiteComponent_toHeckeCharacter`),
  shift
  ({forward (full := MonoidHom.IsHeckeOfType.shift_toHeckeCharacter)}`shift_toHeckeCharacter`),
  radial triviality
  ({forward (full := MonoidHom.IsHeckeOfType.toHeckeCharacter_apply_ideleClassNormSection)}`toHeckeCharacter_apply_ideleClassNormSection`),
  complex infinity type
  ({forward (full := MonoidHom.IsHeckeOfType.complexComponent_toHeckeCharacter)}`complexComponent_toHeckeCharacter`,
  {forward (full := MonoidHom.IsHeckeOfType.complexAngularFrequency_toHeckeCharacter)}`complexAngularFrequency_toHeckeCharacter`),
  power compatibility
  ({forward (full := MonoidHom.IsHeckeOfType.toHeckeCharacter_pow)}`toHeckeCharacter_pow`), and
  nontriviality
  ({forward (full := MonoidHom.IsHeckeOfType.pow_ne_one_of_isComplex)}`pow_ne_one_of_isComplex`,
  {forward (full := MonoidHom.IsHeckeOfType.ne_one_of_isComplex)}`ne_one_of_isComplex`,
  {forward (full := MonoidHom.IsHeckeOfType.exists_toHeckeCharacter_normOne_ne_one)}`exists_toHeckeCharacter_normOne_ne_one`).

## Provenance

The definition {forward}`MonoidHom.IsHeckeOfType` corresponds to the predicate New.IsHeckeOfType of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), file
[src/Lib/ClassField/HeckeL/EulerProduct.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/ClassField/HeckeL/EulerProduct.lean).
The unitarity, powers, and nontriviality of Hecke characters of type $`n` correspond to the source's
unitarity lemma for New.IsHeckeOfType, the source's bound on the Euler coefficients of
New.IsHeckeOfType, the source's power lemma New.IsHeckeOfType.pow, and the source's nontriviality
lemma for New.IsHeckeOfType of grh-lean (at commit [72fead102f][grhlean-72fead1]), file
[src/Lib/ClassField/HeckeL/ContinuationAtOne.lean][ContinuationAtOne].

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich (eds.), _Algebraic Number Theory_, Chapter XV.
* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §6.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ContinuationAtOne]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace MonoidHom

section HeckeType

variable {K : Type*} [Field K] [NumberField K]

/-- A character {lean}`ψ` of the finite ideles of a number field {lean}`K` is a *Hecke character of
type {lean}`n`*, for integers $`n(w)` indexed by the infinite places $`w` of {lean}`K`, when its
kernel is open and $`\psi(x) \prod_w (\Phi_w(x) / |\Phi_w(x)|)^n_w = 1` for every $`x \in K^x`,
where $`\Phi_w`, i.e. {name}`NumberField.InfinitePlace.embedding` of $`w`, is the embedding
$`K \to \mathbb{C}` inducing $`w` chosen by Mathlib. Replacing $`\Phi_w` by its complex conjugate
replaces $`n_w` by $`-n_w`. -/
structure IsHeckeOfType (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) :
    Prop where
  /-- The kernel of {lean}`ψ` is open. -/
  isOpen_ker : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  /-- On the principal finite ideles, {lean}`ψ` inverts the angular character of type {lean}`n`. -/
  map_unitEmbedding_mul_prod_eq_one (x : Kˣ) :
    (ψ (unitEmbedding (𝓞 K) K x) : ℂ) *
      ∏ w, (w.embedding (x : K) / (‖w.embedding (x : K)‖ : ℂ)) ^ n w = 1

variable {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ} {n : InfinitePlace K → ℤ}

/-- *A Hecke character of type {lean}`n` is unitary*: $`|\psi(x)| = 1` for every finite idele
{lean}`x`. As the kernel of {lean}`ψ` is open, some power $`x^N` with $`N > 0` has the value of
{lean}`ψ` at a principal finite idele $`\gamma`
({name}`MonoidHom.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker`), where {lean}`ψ` is a product of
complex numbers of modulus one. -/
theorem IsHeckeOfType.norm_eq_one (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ‖(ψ x : ℂ)‖ = 1 := by
  obtain ⟨N, hN, h⟩ := ψ.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker hψ.isOpen_ker
  obtain ⟨γ, -, he⟩ := h x
  -- every factor `Φ_w(γ) / |Φ_w(γ)|` of the angular character has modulus one
  have hprod : ‖∏ w, (w.embedding (γ : K) / (‖w.embedding (γ : K)‖ : ℂ)) ^ n w‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hne : ‖w.embedding (γ : K)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero _).mpr γ.ne_zero)
    rw [norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self hne, one_zpow]
  have hγ := congrArg norm (hψ.map_unitEmbedding_mul_prod_eq_one γ)
  rw [norm_mul, hprod, mul_one, norm_one, ← he, Units.val_pow_eq_pow_val, norm_pow] at hγ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp hγ

/-- The Euler coefficients of a Hecke character of type {lean}`n` have modulus one. -/
theorem IsHeckeOfType.norm_heckeCoeff (hψ : ψ.IsHeckeOfType n)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ‖ψ.heckeCoeff ϖ v‖ = 1 := by
  rw [heckeCoeff_def]
  exact hψ.norm_eq_one _

/-- Powers of a Hecke character of type {lean}`n` are Hecke characters of the scaled type. -/
theorem IsHeckeOfType.pow (hψ : ψ.IsHeckeOfType n) (k : ℕ) :
    (ψ ^ k).IsHeckeOfType (fun w ↦ (k : ℤ) * n w) where
  isOpen_ker := Subgroup.isOpen_mono (fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.pow_apply, MonoidHom.mem_ker.mp hx, one_pow]) hψ.isOpen_ker
  map_unitEmbedding_mul_prod_eq_one x := by
    have h := congrArg (· ^ k) (hψ.map_unitEmbedding_mul_prod_eq_one x)
    rw [mul_pow, one_pow, ← Finset.prod_pow, ← Units.val_pow_eq_pow_val] at h
    simpa only [MonoidHom.pow_apply, ← zpow_natCast, ← zpow_mul, mul_comm (n _)] using h

end HeckeType

namespace IsHeckeOfType

open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

variable {K : Type*} [Field K] [NumberField K]

/-- The continuous angular character $`x \mapsto \iota_w(x_w) / |\iota_w(x_w)|` on
{lean}`IdeleGroup (𝓞 K) K` at a single infinite place {lean}`w`. -/
private noncomputable def ideleAngularFactor (w : InfinitePlace K) :
    IdeleGroup (𝓞 K) K →ₜ* ℂˣ :=
  TauCeti.complexAngularCharacter.comp
    ⟨(Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom).comp
        (w.ideleInfiniteCoord (R := 𝓞 K)),
      (Continuous.units_map _
        (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous).comp
        (w.continuous_ideleInfiniteCoord (R := 𝓞 K))⟩

private theorem coe_ideleAngularFactor_apply (w : InfinitePlace K) (x : IdeleGroup (𝓞 K) K) :
    (ideleAngularFactor w x : ℂ) =
      InfinitePlace.Completion.extensionEmbedding w (w.ideleInfiniteCoord x : w.Completion) /
        ‖InfinitePlace.Completion.extensionEmbedding w
          (w.ideleInfiniteCoord x : w.Completion)‖ := by
  simp [ideleAngularFactor, TauCeti.coe_complexAngularCharacter_apply]

/-- The continuous idele-group character
$`x \mapsto (\prod_w (\iota_w(x_w) / |\iota_w(x_w)|)^n_w) \cdot \psi(x_f)`. -/
private noncomputable def toHeckeCharacterIdele {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) : IdeleGroup (𝓞 K) K →ₜ* ℂˣ :=
  (∏ w : InfinitePlace K, ideleAngularFactor w ^ n w) *
    (⟨ψ, MonoidHom.continuous_of_isOpen_ker ψ hψ.isOpen_ker⟩ :
      (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* ℂˣ).comp
      ⟨IdeleGroup.toFiniteIdele (𝓞 K) K, IdeleGroup.continuous_toFiniteIdele (𝓞 K) K⟩

private theorem toHeckeCharacterIdele_apply {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : IdeleGroup (𝓞 K) K) :
    (toHeckeCharacterIdele hψ x : ℂ) =
      (∏ w : InfinitePlace K,
        (InfinitePlace.Completion.extensionEmbedding w (w.ideleInfiniteCoord x : w.Completion) /
          ‖InfinitePlace.Completion.extensionEmbedding w
            (w.ideleInfiniteCoord x : w.Completion)‖) ^ n w) *
        (ψ (IdeleGroup.toFiniteIdele (𝓞 K) K x) : ℂ) := by
  simp [toHeckeCharacterIdele, coe_ideleAngularFactor_apply]

private theorem toHeckeCharacterIdele_unitEmbedding {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (γ : Kˣ) :
    toHeckeCharacterIdele hψ (IdeleGroup.unitEmbedding (𝓞 K) K γ) = 1 := by
  apply Units.ext
  rw [Units.val_one, toHeckeCharacterIdele_apply, IdeleGroup.toFiniteIdele_unitEmbedding]
  have hinf (w : InfinitePlace K) :
      InfinitePlace.Completion.extensionEmbedding w
          (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K γ) : w.Completion) =
        w.embedding (γ : K) := by
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    exact InfiniteAdeleRing.extensionEmbedding_algebraMap_apply w (γ : K)
  simp_rw [hinf]
  rw [mul_comm]
  exact hψ.map_unitEmbedding_mul_prod_eq_one γ

/-- *The idele-class Hecke character of a finite-idele Hecke character of type {lean}`n`.* On an
idele $`(x_{\infty}, x_f)`, it evaluates to
$`\psi(x_f) \prod_w (\iota_w(x_w) / |\iota_w(x_w)|)^n_w`, which is trivial on principal ideles by
{name}`IsHeckeOfType.map_unitEmbedding_mul_prod_eq_one` and continuous because {lean}`ψ.ker` is
open. -/
noncomputable def toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) : HeckeCharacter K :=
  ContinuousMonoidHom.liftOfIsQuotientMap
    (⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ :
      IdeleGroup (𝓞 K) K →ₜ* IdeleClassGroup (𝓞 K) K)
    (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 K) K))
    (toHeckeCharacterIdele hψ) fun x hx ↦ by
      obtain ⟨γ, rfl⟩ :=
        (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 K) K) x).mp
          (MonoidHom.mem_ker.mp hx)
      exact toHeckeCharacterIdele_unitEmbedding hψ γ

/-- Evaluating {lean}`hψ.toHeckeCharacter` on an idele representative multiplies the angular
character at infinity by {lean}`ψ` on the finite part. -/
@[simp]
theorem toHeckeCharacter_apply_mk {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : IdeleGroup (𝓞 K) K) :
    (hψ.toHeckeCharacter (QuotientGroup.mk x) : ℂ) =
      (∏ w : InfinitePlace K,
        (InfinitePlace.Completion.extensionEmbedding w (w.ideleInfiniteCoord x : w.Completion) /
          ‖InfinitePlace.Completion.extensionEmbedding w
            (w.ideleInfiniteCoord x : w.Completion)‖) ^ n w) *
        (ψ (IdeleGroup.toFiniteIdele (𝓞 K) K x) : ℂ) := by
  have h : hψ.toHeckeCharacter (QuotientGroup.mk x) = toHeckeCharacterIdele hψ x :=
    ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply
      (⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ :
        IdeleGroup (𝓞 K) K →ₜ* IdeleClassGroup (𝓞 K) K)
      (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 K) K))
      (toHeckeCharacterIdele hψ) _ x
  rw [h, toHeckeCharacterIdele_apply]

/-- Evaluating {lean}`hψ.toHeckeCharacter` on a finite idele gives {lean}`ψ`. -/
@[simp]
theorem toHeckeCharacter_apply_ofFiniteIdele {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    hψ.toHeckeCharacter (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K x)) = ψ x := by
  apply Units.ext
  simp [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele]

/-- The finite restriction of {lean}`hψ.toHeckeCharacter` is {lean}`ψ`. -/
theorem finitePart_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    hψ.toHeckeCharacter.finitePart x = ψ x := by
  simp

/-- The Euler coefficients of {lean}`hψ.toHeckeCharacter` equal {lean}`ψ.heckeCoeff`. -/
theorem finiteComponent_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (hψ.toHeckeCharacter.finiteComponent v (ϖ v) : ℂ) = ψ.heckeCoeff ϖ v := by
  rw [← finitePart_unitsOfAdicCompletion, finitePart_toHeckeCharacter, MonoidHom.heckeCoeff_def]

/-- {lean}`hψ.toHeckeCharacter` is unitary, hence has shift $`0`. -/
@[simp]
theorem shift_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) : hψ.toHeckeCharacter.shift = 0 := by
  refine (HeckeCharacter.shift_eq_zero_iff _).mpr fun c ↦ QuotientGroup.induction_on c fun x ↦ ?_
  rw [toHeckeCharacter_apply_mk, norm_mul, hψ.norm_eq_one, mul_one, norm_prod]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hne : (x : NumberField.AdeleRing (𝓞 K) K).1 w ≠ 0 := by
    simpa only [InfinitePlace.coe_ideleInfiniteCoord] using (w.ideleInfiniteCoord x).ne_zero
  simp [hne]

/-- {lean}`hψ.toHeckeCharacter` is trivial on every positive radial section. -/
@[simp]
theorem toHeckeCharacter_apply_ideleClassNormSection {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    hψ.toHeckeCharacter (ideleClassNormSection K w t) = 1 := by
  apply Units.ext
  simp only [ideleClassNormSection_eq_ofCompletion, IdeleClassGroup.ofCompletion_apply,
    toHeckeCharacter_apply_mk, IdeleGroup.toFiniteIdele_ofCompletion, map_one, Units.val_one,
    mul_one]
  refine Finset.prod_eq_one fun w' _ ↦ ?_
  rcases eq_or_ne w w' with rfl | hw'
  · have hpos : 0 < ((t : ℝ≥0) : ℝ) ^ (w.mult : ℝ)⁻¹ :=
      Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)) _
    simp [w.ideleInfiniteCoord_ofCompletion_self, InfinitePlace.coe_completionNormSection,
      InfinitePlace.Completion.extensionEmbedding_ofReal, abs_of_pos hpos, hpos.ne']
  · simp [w'.ideleInfiniteCoord_ofCompletion_of_ne (R := 𝓞 K) hw'.symm]

/-- At a complex place {lean}`w`, the complex local component of {lean}`hψ.toHeckeCharacter` is
purely angular with frequency {lean}`n w`. -/
theorem complexComponent_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (w : {w : InfinitePlace K // w.IsComplex}) :
    hψ.toHeckeCharacter.complexComponent w = complexUnitsCharacter 0 (n w.val) := by
  classical
  ext z
  simp only [complexComponent_apply, infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
    toHeckeCharacter_apply_mk, IdeleGroup.toFiniteIdele_ofCompletion, map_one, Units.val_one,
    mul_one, coe_complexUnitsCharacter_apply, Complex.cpow_zero, one_mul]
  rw [Finset.prod_eq_single w.val]
  · simp [w.val.ideleInfiniteCoord_ofCompletion_self]
  · intro v _ hv
    simp [v.ideleInfiniteCoord_ofCompletion_of_ne (R := 𝓞 K) hv]
  · simp

/-- At a complex place {lean}`w`, the complex angular frequency of {lean}`hψ.toHeckeCharacter` is
{lean}`n w`. -/
@[simp]
theorem complexAngularFrequency_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (w : {w : InfinitePlace K // w.IsComplex}) :
    hψ.toHeckeCharacter.infinityType.complexAngularFrequency w = n w.val := by
  have h := (hψ.toHeckeCharacter.complexComponent_eq w).symm.trans
    (hψ.complexComponent_toHeckeCharacter w)
  exact (complexUnitsCharacter_inj.mp h).2

/-- {name}`toHeckeCharacter` commutes with natural-number powers. -/
@[simp]
theorem toHeckeCharacter_pow {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (k : ℕ) :
    (hψ.pow k).toHeckeCharacter = hψ.toHeckeCharacter ^ k := by
  apply HeckeCharacter.finitePart_injective
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  simp [map_pow]

/-- If {lean}`n w ≠ 0` at some complex place {lean}`w`, then every positive power of {lean}`ψ` is
nontrivial. -/
theorem pow_ne_one_of_isComplex {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) {w : InfinitePlace K} (hw : w.IsComplex)
    (hn : n w ≠ 0) {k : ℕ} (hk : k ≠ 0) : ψ ^ k ≠ 1 := by
  intro h
  have hfin : hψ.toHeckeCharacter.finitePart ^ k = 1 := by
    refine ContinuousMonoidHom.ext fun x ↦ ?_
    have hx : (ψ x) ^ k = 1 := by
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using DFunLike.congr_fun h x
    rw [_root_.pow_apply, hψ.finitePart_toHeckeCharacter, hx, _root_.one_apply]
  exact hψ.toHeckeCharacter.finitePart_pow_ne_one_of_complexAngularFrequency_ne_zero
    (w := ⟨w, hw⟩) (by simpa [hψ.complexAngularFrequency_toHeckeCharacter] using hn) hk hfin

/-- If {lean}`n w ≠ 0` at some complex place {lean}`w`, then {lean}`ψ` is nontrivial. -/
theorem ne_one_of_isComplex {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) {w : InfinitePlace K} (hw : w.IsComplex)
    (hn : n w ≠ 0) : ψ ≠ 1 := by
  intro h
  exact hψ.pow_ne_one_of_isComplex hw hn one_ne_zero
    (by rw [h]; exact MonoidHom.ext fun _ ↦ by simp)

/-- {lean}`hψ.toHeckeCharacter` is nontrivial on $`C_K^1` whenever $`\psi \ne 1`. -/
theorem exists_toHeckeCharacter_normOne_ne_one {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (hψ₁ : ψ ≠ 1) :
    ∃ c : IdeleClassGroup.normOne K, hψ.toHeckeCharacter c ≠ 1 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [hψ.toHeckeCharacter.exists_apply_normOne_ne_one_iff
    (hψ.toHeckeCharacter_apply_ideleClassNormSection w)]
  intro h1
  apply hψ₁
  ext x
  have hx := hψ.finitePart_toHeckeCharacter x
  rw [h1, map_one] at hx
  exact congrArg Units.val hx.symm

end IsHeckeOfType

end MonoidHom
