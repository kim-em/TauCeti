/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.Analysis.Fourier.CharacterAnnihilator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CosetExpansion
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.Analysis.Fourier.Dilation
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier analysis on the finite adeles of a number field

Let $`K` be a number field, $`\mathbb{A}_f` its finite adeles, {forward_lean}`Ô` the integral finite
adeles, $`\psi_f` the standard character of $`\mathbb{A}_f`
({forward_lean (ns := TauCeti.GlobalNumberFields)}`finiteAdeleAddChar`) and $`\mu_f` the Haar
measure giving {forward_lean}`Ô` mass one
({forward_lean (ns := TauCeti.GlobalNumberFields)}`finiteAdeleHaar`). This file develops the Fourier
transform $`\mathcal{F}_f g (y) = \int \psi_f(-x y) g(x) \, d\mu_f(x)`
({forward (full := TauCeti.GlobalNumberFields.finiteAdeleFourier)}`finiteAdeleFourier`) on the space
$`C_c^{\infty}(\mathbb{A}_f)` of locally constant compactly supported functions, the finite part of
the adelic Schwartz–Bruhat space of
{module -checked}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Basic`.

The lattices are the adelic ideals $`I \hat{O}` =
{name}`IsDedekindDomain.FiniteAdeleRing.finiteAdelicIdeal` $`I` of the nonzero fractional ideals
$`I`; when a finite idele $`t` represents $`I`, $`I \hat{O} = t \hat{O}`. For any Dedekind domain
they form a basis of neighbourhoods of $`0` and every compact set lies in one of them
({name}`IsDedekindDomain.FiniteAdeleRing.exists_finiteAdelicIdeal_subset_of_mem_nhds_zero`,
{name}`IsDedekindDomain.FiniteAdeleRing.exists_subset_finiteAdelicIdeal_of_isCompact`), so a test
function is supported in some $`t \hat{O}` and invariant under translation by some other
$`t' \hat{O}` ({name}`IsDedekindDomain.FiniteAdeleRing.exists_finiteAdelicIdeal_forall_add_eq`). For
a number field the annihilator of $`I \hat{O}` under $`(x, y) \mapsto \psi_f(x y)` is
$`\mathfrak{D}^{-1} I^{-1} \hat{O}`, with $`\mathfrak{D}^{-1}` the inverse different, so the
annihilator of the annihilator is $`I \hat{O}` again, and
$`\mu_f(I \hat{O}) \, \mu_f(\mathfrak{D}^{-1} I^{-1} \hat{O}) = \mu_f(\mathfrak{D}^{-1} \hat{O})`
because $`\mu_f(t \hat{O})` is the Haar character of $`t`, and
$`\mu_f(\mathfrak{D}^{-1} \hat{O}) = |d_K|`
({name}`TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal`,
{name}`TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal_dual_one`). The Fourier
identities for character annihilators ({module}`TauCeti.Analysis.Fourier.CharacterAnnihilator`) then
show that $`\mathcal{F}_f` maps $`C_c^{\infty}(\mathbb{A}_f)` to itself and give Fourier inversion
$`\mathcal{F}_f (\mathcal{F}_f g) (x) = |d_K| \cdot g (-x)`. The self-dual measure for $`\psi_f` is
therefore $`|d_K|^{-1/2} \mu_f`. By Tate's thesis (§2.2) this is the product of the local self-dual
measures $`N(\mathfrak{D}_v)^{-1/2} dx_v`; that comparison is not formalized here.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleFourier`: the Fourier transform on the finite
  adeles.
* {forward}`TauCeti.GlobalNumberFields.compactlySupportedFiniteAdeleFourier`: the same transform as
  a $`\mathbb{C}`-linear endomorphism of $`C_c^{\infty}(\mathbb{A}_f)`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.characterAnnihilator_finiteAdelicIdeal`: the annihilator of
  $`I \hat{O}` is $`\mathfrak{D}^{-1} I^{-1} \hat{O}`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleFourier_indicator_sub`: the transform of the
  indicator of a coset $`a + I \hat{O}` is
  $`\psi_f(-a \cdot) \, \mu_f(I \hat{O}) \, 1_{\mathfrak{D}^{-1} I^{-1} \hat{O}}`.
* {forward}`TauCeti.GlobalNumberFields.isLocallyConstant_finiteAdeleFourier`,
  {forward}`TauCeti.GlobalNumberFields.hasCompactSupport_finiteAdeleFourier`: $`\mathcal{F}_f`
  preserves $`C_c^{\infty}(\mathbb{A}_f)`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleFourier_finiteAdeleFourier`: Fourier inversion
  $`\mathcal{F}_f (\mathcal{F}_f g) (x) = |d_K| \cdot g (-x)` on $`C_c^{\infty}(\mathbb{A}_f)`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §§3.2, 4.1.
* D. Ramakrishnan and R. J. Valenza, _Fourier Analysis on Number Fields_, Graduate Texts in
  Mathematics 186, Springer, 1999, §5.1.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Set Function
open scoped Topology Pointwise nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-- The inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1` of `K`, as a unit. -/
local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-! ### Annihilators of adelic ideals -/

/-- *The annihilator of an adelic ideal.* Under the pairing $`(x, y) \mapsto \psi_f(x y)`, the
annihilator of $`I \hat{O}` is $`\mathfrak{D}^{-1} I^{-1} \hat{O}`, where $`\mathfrak{D}^{-1}` is
the inverse different. For $`I = 1` this is
{name}`TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff`. -/
theorem characterAnnihilator_finiteAdelicIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdelicIdeal I).toAddSubgroup.characterAnnihilator (finiteAdeleAddChar K)
        (LinearMap.mul 𝔸f 𝔸f) =
      (finiteAdelicIdeal (𝔇⁻¹ * I⁻¹)).toAddSubgroup := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  ext w
  rw [AddSubgroup.mem_characterAnnihilator, Submodule.mem_toAddSubgroup,
    mem_finiteAdelicIdeal_iff (d * t⁻¹) (by rw [map_mul, map_inv, hd, ht])]
  -- `u ∈ I Ô` exactly when `u = t o` with `o ∈ Ô`, so the condition is on `t w`.
  have hiff : (∀ u ∈ (finiteAdelicIdeal I).toAddSubgroup,
      finiteAdeleAddChar K (LinearMap.mul 𝔸f 𝔸f u w) = 1) ↔
      ∀ o ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K ((t * w) * o) = 1 := by
    simp only [Submodule.mem_toAddSubgroup, mem_finiteAdelicIdeal_iff t ht, LinearMap.mul_apply']
    refine ⟨fun h o ho ↦ ?_, fun h u hu ↦ ?_⟩
    · convert h (t * o) (by rwa [Units.inv_mul_cancel_left]) using 2
      ring
    · have := h _ hu
      rwa [mul_mul_mul_comm, Units.mul_inv, one_mul, mul_comm] at this
  rw [hiff, forall_finiteAdeleAddChar_mul_eq_one_iff, mem_finiteAdelicIdeal_iff d hd]
  simp only [mul_inv_rev, inv_inv, Units.val_mul]
  ring_nf

/-- $`\mathfrak{D}^{-1} I^{-1}` is the fractional ideal of $`d t^{-1}` when {lean}`d` represents
$`\mathfrak{D}^{-1}` and {lean}`t` represents $`I`. -/
private theorem toFractionalIdeal_mul_inv {d t : 𝔸fˣ}
    (hd : toFractionalIdeal d = (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * (toFractionalIdeal t)⁻¹ =
      toFractionalIdeal (d * t⁻¹) := by
  rw [map_mul, map_inv, hd]

/-- *The annihilator of an open subgroup is compact.* An open subgroup contains an adelic
ideal $`t \hat{O}`, whose annihilator $`\mathfrak{D}^{-1} t^{-1} \hat{O}` is compact. -/
theorem isCompact_characterAnnihilator_finiteAdeleAddChar_of_isOpen {U : AddSubgroup 𝔸f}
    (hU : IsOpen (U : Set 𝔸f)) :
    IsCompact (U.characterAnnihilator (finiteAdeleAddChar K) (LinearMap.mul 𝔸f 𝔸f) : Set 𝔸f) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero (hU.mem_nhds U.zero_mem)
  have hle := AddSubgroup.characterAnnihilator_anti (ψ := finiteAdeleAddChar K)
    (L := LinearMap.mul 𝔸f 𝔸f) (U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup)
    (U' := U) ht
  rw [characterAnnihilator_finiteAdelicIdeal] at hle
  exact (Units.isCompact_finiteAdelicIdeal _).of_isClosed_subset
    (U.isClosed_characterAnnihilator fun _ _ ↦
      continuous_finiteAdeleAddChar_mul.comp₂ continuous_const continuous_id) hle

/-! ### The Fourier transform -/

variable (K) in
/-- *The Fourier transform on the finite adeles*, for the standard character $`\psi_f` and the
normalized Haar measure $`\mu_f` ({name}`finiteAdeleHaar`):
$`\mathcal{F}_f g (y) = \int \psi_f(-x y) g(x) \, d\mu_f(x)`. It is
{name}`VectorFourier.fourierIntegral` for the multiplication pairing. -/
def finiteAdeleFourier (g : 𝔸f → ℂ) : 𝔸f → ℂ :=
  VectorFourier.fourierIntegral (finiteAdeleAddChar K) (finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f) g

theorem finiteAdeleFourier_apply (g : 𝔸f → ℂ) (y : 𝔸f) :
    finiteAdeleFourier K g y = ∫ x, finiteAdeleAddChar K (-(x * y)) • g x ∂finiteAdeleHaar K :=
  (rfl)

/-- The finite adelic transform is additive on integrable functions. -/
theorem finiteAdeleFourier_add {f g : 𝔸f → ℂ} (hf : Integrable f (finiteAdeleHaar K))
    (hg : Integrable g (finiteAdeleHaar K)) :
    finiteAdeleFourier K (f + g) = finiteAdeleFourier K f + finiteAdeleFourier K g :=
  VectorFourier.fourierIntegral_add continuous_finiteAdeleAddChar continuous_mul hf hg

/-- The finite adelic transform is $`\mathbb{C}`-homogeneous. -/
theorem finiteAdeleFourier_smul (c : ℂ) (g : 𝔸f → ℂ) :
    finiteAdeleFourier K (c • g) = c • finiteAdeleFourier K g :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ c

/-- The finite adelic transform of zero is zero. -/
@[simp]
theorem finiteAdeleFourier_zero : finiteAdeleFourier K 0 = 0 := by
  simpa using finiteAdeleFourier_smul (K := K) 0 0

/-- *The finite transform of a coset indicator.* For a nonzero fractional ideal {lean}`I`,
$`\mathcal{F}_f 1_{a + I \hat{O}} (y) = \psi_f(-a y) \, \mu_f(I \hat{O}) \, 1_{\mathfrak{D}^{-1} I^{-1} \hat{O}} (y)`.
-/
theorem finiteAdeleFourier_indicator_sub (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a y : 𝔸f) :
    finiteAdeleFourier K (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - a)) y =
      finiteAdeleAddChar K (-(a * y)) •
        (finiteAdelicIdeal (𝔇⁻¹ * I⁻¹) : Set 𝔸f).indicator
          (fun _ ↦ (((finiteAdeleHaar K).real (finiteAdelicIdeal I) : ℝ) : ℂ)) y := by
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup_comp_sub_right
    (finiteAdeleAddChar K) (finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f)
    (U := (finiteAdelicIdeal I).toAddSubgroup) (isOpen_finiteAdelicIdeal I).measurableSet
    (1 : ℂ) a) y
  rw [characterAnnihilator_finiteAdelicIdeal] at h
  simp only [Submodule.coe_toAddSubgroup, LinearMap.mul_apply', Complex.real_smul, mul_one] at h
  rw [finiteAdeleFourier, Pi.one_def]
  exact h

/-- *Local constancy of the finite adelic transform.* The transform of a compactly supported
function is locally constant: the support lies in a compact adelic ideal $`t \hat{O}`, whose
annihilator is an open subgroup of periods of the transform. -/
theorem isLocallyConstant_finiteAdeleFourier {g : 𝔸f → ℂ} (hgc : HasCompactSupport g) :
    IsLocallyConstant (finiteAdeleFourier K g) := by
  obtain ⟨t, ht⟩ := exists_subset_finiteAdelicIdeal_of_isCompact hgc.isCompact
  exact VectorFourier.isLocallyConstant_fourierIntegral _ _ _
    (U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup)
    (Units.isCompact_finiteAdelicIdeal _) continuous_finiteAdeleAddChar_mul
    ((subset_tsupport g).trans ht)

/-- *Compact support of the finite adelic transform.* The transform of a locally constant
compactly supported function is supported in the annihilator of an adelic ideal of periods, which
is compact. -/
theorem hasCompactSupport_finiteAdeleFourier {g : 𝔸f → ℂ} (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) : HasCompactSupport (finiteAdeleFourier K g) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_forall_add_eq hg hgc
  exact VectorFourier.hasCompactSupport_fourierIntegral _ _ _
    (U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup) (fun u hu x ↦ ht u hu x)
    (isCompact_characterAnnihilator_finiteAdeleAddChar_of_isOpen (isOpen_finiteAdelicIdeal _))

/-- *Double annihilators of adelic ideals.* The annihilator of the annihilator of $`I \hat{O}`, for
the transposed pairing, is $`I \hat{O}`. -/
theorem characterAnnihilator_characterAnnihilator_finiteAdelicIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((finiteAdelicIdeal I).toAddSubgroup.characterAnnihilator (finiteAdeleAddChar K)
        (LinearMap.mul 𝔸f 𝔸f)).characterAnnihilator (finiteAdeleAddChar K)
        (LinearMap.mul 𝔸f 𝔸f).flip =
      (finiteAdelicIdeal I).toAddSubgroup := by
  rw [LinearMap.flip_mul, characterAnnihilator_finiteAdelicIdeal,
    characterAnnihilator_finiteAdelicIdeal]
  rw [mul_inv, inv_inv, mul_inv_cancel_left]

/-- The volumes of $`t \hat{O}` for $`\mu_f` and of its annihilator $`d t^{-1} \hat{O}` for
$`\chi(d)^{-1} \mu_f` are reciprocal, where {lean}`d` represents $`\mathfrak{D}^{-1}` and $`\chi` is
the Haar character. -/
private theorem real_mul_real_characterAnnihilator {d : 𝔸fˣ}
    (hd : toFractionalIdeal d = (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) (t : 𝔸fˣ) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal (toFractionalIdeal t)) *
      ((distribHaarChar 𝔸f d)⁻¹ • finiteAdeleHaar K).real
        ((finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup.characterAnnihilator
          (finiteAdeleAddChar K) (LinearMap.mul 𝔸f 𝔸f)) = 1 := by
  have ht0 : distribHaarChar 𝔸f t ≠ 0 := (distribHaarChar_pos (A := 𝔸f)).ne'
  have hd0 : distribHaarChar 𝔸f d ≠ 0 := (distribHaarChar_pos (A := 𝔸f)).ne'
  rw [characterAnnihilator_finiteAdelicIdeal, toFractionalIdeal_mul_inv hd,
    Submodule.coe_toAddSubgroup, measureReal_def, measureReal_def, smul_apply,
    finiteAdeleHaar_finiteAdelicIdeal, finiteAdeleHaar_finiteAdelicIdeal, map_mul, map_inv]
  simp only [ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul, ENNReal.coe_toReal,
    ← NNReal.coe_mul, NNReal.coe_eq_one]
  field_simp

/-- *Fourier inversion on the finite adeles for an integrable function with an ideal of periods.* If
{lean}`g` is integrable and invariant under translation by $`t \hat{O}`, then
$`\mathcal{F}_f (\mathcal{F}_f g) (x) = |d_K| \cdot g (-x)`. The factor
$`|d_K| = \mu_f(\mathfrak{D}^{-1} \hat{O})` is the square of the constant by which the normalized
measure $`\mu_f` differs from the self-dual one $`|d_K|^{-1/2} \mu_f`. -/
theorem finiteAdeleFourier_finiteAdeleFourier_of_forall_add_eq {g : 𝔸f → ℂ}
    (hg : Integrable g (finiteAdeleHaar K)) {t : 𝔸fˣ}
    (hper : ∀ u ∈ finiteAdelicIdeal (toFractionalIdeal t), ∀ x, g (x + u) = g x) (x : 𝔸f) :
    finiteAdeleFourier K (finiteAdeleFourier K g) x = |(discr K : ℝ)| • g (-x) := by
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  set c := distribHaarChar 𝔸f d
  have hc : c ≠ 0 := (distribHaarChar_pos (A := 𝔸f)).ne'
  set U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup
  have hA : MeasurableSet
      (U.characterAnnihilator (finiteAdeleAddChar K) (LinearMap.mul 𝔸f 𝔸f) : Set 𝔸f) := by
    rw [characterAnnihilator_finiteAdelicIdeal]
    exact (isOpen_finiteAdelicIdeal _).measurableSet
  -- Inversion holds exactly for the pair of measures `μ_f` and `c⁻¹ μ_f`.
  have key := VectorFourier.fourierIntegral_fourierIntegral_of_periodic (finiteAdeleAddChar K)
    (finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f) (c⁻¹ • finiteAdeleHaar K)
    continuous_finiteAdeleAddChar continuous_mul (U := U)
    (isOpen_finiteAdelicIdeal _).measurableSet hA
    (characterAnnihilator_characterAnnihilator_finiteAdelicIdeal _).le
    (real_mul_real_characterAnnihilator hd t) hg (fun u hu y ↦ hper u hu y) x
  rw [VectorFourier.fourierIntegral_smul_nnreal_measure, LinearMap.flip_mul, Pi.smul_apply] at key
  have hreal : |(discr K : ℝ)| = c := by
    rw [← finiteAdeleHaar_real_finiteAdelicIdeal_dual_one, measureReal_def, ← hd,
      finiteAdeleHaar_finiteAdelicIdeal, ENNReal.coe_toReal]
  rw [hreal, ← key, smul_smul, NNReal.coe_inv,
    mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hc), one_smul]
  -- `key` is stated for `VectorFourier.fourierIntegral`, which `finiteAdeleFourier` unfolds to.
  simp only [finiteAdeleFourier]

/-- *Fourier inversion on the finite adeles.* For a locally constant compactly supported {lean}`g`,
$`\mathcal{F}_f (\mathcal{F}_f g) (x) = |d_K| \cdot g (-x)`. -/
theorem finiteAdeleFourier_finiteAdeleFourier {g : 𝔸f → ℂ} (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) (x : 𝔸f) :
    finiteAdeleFourier K (finiteAdeleFourier K g) x = |(discr K : ℝ)| • g (-x) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_forall_add_eq hg hgc
  exact finiteAdeleFourier_finiteAdeleFourier_of_forall_add_eq
    (hg.continuous.integrable_of_hasCompactSupport hgc) ht x

variable (K) in
/-- *The finite adelic Fourier transform on $`C_c^{\infty}(\mathbb{A}_f)`*, as a
$`\mathbb{C}`-linear endomorphism of the space
{lean}`LocallyConstant.compactlySupported ℂ (FiniteAdeleRing (𝓞 K) K) ℂ` of locally constant
compactly supported functions. -/
def compactlySupportedFiniteAdeleFourier :
    LocallyConstant.compactlySupported ℂ 𝔸f ℂ →ₗ[ℂ] LocallyConstant.compactlySupported ℂ 𝔸f ℂ where
  toFun g := ⟨⟨finiteAdeleFourier K g,
      isLocallyConstant_finiteAdeleFourier (LocallyConstant.mem_compactlySupported.1 g.property)⟩,
    LocallyConstant.mem_compactlySupported.2 <| hasCompactSupport_finiteAdeleFourier
      (LocallyConstant.isLocallyConstant _) (LocallyConstant.mem_compactlySupported.1 g.property)⟩
  map_add' f g := by
    refine LocallyConstant.compactlySupported.coeFn_injective ?_
    have hint (h : LocallyConstant.compactlySupported ℂ 𝔸f ℂ) :
        Integrable (h : 𝔸f → ℂ) (finiteAdeleHaar K) :=
      (h : LocallyConstant 𝔸f ℂ).continuous.integrable_of_hasCompactSupport
        (LocallyConstant.mem_compactlySupported.1 h.property)
    exact finiteAdeleFourier_add (hint f) (hint g)
  map_smul' c g := LocallyConstant.compactlySupported.coeFn_injective
    (finiteAdeleFourier_smul c (g : 𝔸f → ℂ))

@[simp]
theorem coe_compactlySupportedFiniteAdeleFourier_apply
    (g : LocallyConstant.compactlySupported ℂ 𝔸f ℂ) :
    ((compactlySupportedFiniteAdeleFourier K g : LocallyConstant 𝔸f ℂ) : 𝔸f → ℂ) =
      finiteAdeleFourier K g :=
  (rfl)

end TauCeti.GlobalNumberFields
