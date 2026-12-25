/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.NumberField.CMField.Subtorus
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Conj
import TauCeti.LinearAlgebra.Determinant.SMul.TensorProduct
import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.TensorProduct
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.Unramified.TraceRepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norms of a CM type and of its complementary type

Let $`\Phi` be a CM type on a number field $`E`, $`\iota\Phi` its complementary type, and
$`k \subseteq \mathbb{C}` a subfield containing the reflex field $`E^* = (\iota\Phi)^*`. The reflex
norms satisfy

$`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = \operatorname{Nm}_{k/\mathbb{Q}}(a)`

({forward}`TauCeti.CMType.reflexNorm_mul_reflexNorm_star`); if $`k` has infinite degree, both sides
are the junk value $`1`. In finite degree, the direct sum $`V \oplus V'` of the representations with
the type traces of $`\Phi` and $`\iota\Phi` has trace $`\operatorname{Tr}_{E/\mathbb{Q}}`, as does
$`k \otimes_{\mathbb{Q}} E`, so the two are isomorphic
({name}`TauCeti.exists_linearEquiv_of_trace_eq`). The determinant over $`E` of $`a \in k` on
$`V \oplus V'` is the product of the reflex norms ({name}`TauCeti.smulDet_prod`), and on
$`k \otimes_{\mathbb{Q}} E` it is $`\operatorname{Nm}_{k/\mathbb{Q}}(a)`
({name}`TauCeti.smulDet_tensorProduct`).

With $`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}`
({name}`TauCeti.CMType.reflexNorm_star_apply_complexConj`) this gives Milne's identity
$`N_{k,\Phi}(a) \cdot \iota_E(N_{k,\Phi}(a)) = \operatorname{Nm}_{k/\mathbb{Q}}(a)` on rational
points of a CM field ({forward}`TauCeti.CMType.reflexNorm_mul_complexConj_reflexNorm`; Milne,
_Complex Multiplication_, Remark 1.24(b), p.16).

The same identities hold on $`R`-points, for $`k` of finite degree and a commutative
$`\mathbb{Q}`-algebra $`R`, with the reflex norm
$`N_{k,\Phi} : k \otimes_{\mathbb{Q}} R \to E \otimes_{\mathbb{Q}} R` of
{name}`TauCeti.CMType.reflexNormBaseChange`: the determinant after base change of the scalar action
on $`V \times V'` is the product of those on $`V` and $`V'`
({name}`TauCeti.smulDetBaseChange_prod`), on $`k \otimes_{\mathbb{Q}} E` it is the norm of
$`R \otimes_{\mathbb{Q}} k` over $`R` ({name}`TauCeti.smulDetBaseChange_tensorProduct`), and the
semilinear twist by $`\sigma` becomes $`\sigma^{-1} \otimes id`
({name}`TauCeti.smulDetBaseChange_eq_map_symm_of_map_smul`).

## Main results

* {forward}`TauCeti.CMType.exists_linearEquiv_prod_star`: the representations with the type traces
  of $`\Phi` and $`\iota\Phi` add up to $`k \otimes_{\mathbb{Q}} E`.
* {forward}`TauCeti.CMType.reflexNorm_mul_reflexNorm_star`:
  $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = \operatorname{Nm}_{k/\mathbb{Q}}(a)`.
* {forward}`TauCeti.CMType.reflexNorm_mul_complexConj_reflexNorm`: on a CM field,
  $`N_{k,\Phi}(a) \cdot \iota_E(N_{k,\Phi}(a)) = \operatorname{Nm}_{k/\mathbb{Q}}(a)`.
* {forward}`TauCeti.CMType.reflexNormBaseChange_mul_reflexNormBaseChange_star`: on $`R`-points,
  $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = 1 \otimes \operatorname{Nm}_{R \otimes_{\mathbb{Q}} k / R}(a)`.
* {forward}`TauCeti.CMType.reflexNormBaseChange_star_apply`,
  {forward}`TauCeti.CMType.reflexNormBaseChange_star_apply_complexConj`: on $`R`-points,
  $`N_{k,\iota\Phi} = (\sigma^{-1} \otimes \operatorname{id}) \circ N_{k,\Phi}`, and
  $`N_{k,\iota\Phi} = (\iota_E \otimes \operatorname{id}) \circ N_{k,\Phi}` on a CM field.
* {forward}`TauCeti.CMType.reflexNormBaseChange_mul_complexConjBaseChange`: on $`R`-points of a CM
  field,
  $`N_{k,\Phi}(a) \cdot (\iota_E \otimes \operatorname{id})(N_{k,\Phi}(a)) = 1 \otimes \operatorname{Nm}_{R \otimes_{\mathbb{Q}} k / R}(a)`.

## References

* J. S. Milne, _Complex Multiplication_, §1, Remark 1.24(b), p.16, and Remark 1.25, p.17.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace CMType

section Field

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ}

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable
  Algebra.TensorProduct.rightAlgebra

/-- *The representations of a CM type and of its complementary type add up to
$`k \otimes_{\mathbb{Q}} E`.* If {lean}`V` and {lean}`V'` are representations of {lean}`E` over
{lean}`k` with the type traces of {lean}`Φ` and $`\iota\Phi`, then $`V \times V'` is isomorphic to
$`k \otimes_{\mathbb{Q}} E`, on which {lean}`E` acts through the right factor, by a {lean}`k`-linear
isomorphism intertwining the actions of {lean}`E`: both have trace
$`\operatorname{Tr}_{E/\mathbb{Q}}`. -/
theorem exists_linearEquiv_prod_star (Φ : CMType E)
    {V V' : Type*} [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [Module ℚ V] [AddCommGroup V'] [Module E V'] [Module k V']
    [SMulCommClass E k V'] [FiniteDimensional k V'] [Module ℚ V']
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c)
    (hV' : ∀ c : E, (LinearMap.trace k V' (DistribSMul.toLinearMap k V' c) : ℂ) =
      (star Φ).typeTrace c) :
    ∃ e : (V × V') ≃ₗ[k] k ⊗[ℚ] E, ∀ (c : E) (v : V × V'), e (c • v) = c • e v := by
  -- `V ⊕ V'` and `k ⊗_ℚ E` have the same trace `Tr_{E/ℚ}`, so they are isomorphic.
  have htr (c : E) : LinearMap.trace k (V × V') (DistribSMul.toLinearMap k (V × V') c) =
      LinearMap.trace k (k ⊗[ℚ] E) (DistribSMul.toLinearMap k (k ⊗[ℚ] E) c) := by
    -- `c` acts on `k ⊗_ℚ E` as multiplication by `1 ⊗ c`, whose trace is `Tr_{E/ℚ}(c)`.
    have hmul : DistribSMul.toLinearMap k (k ⊗[ℚ] E) c = Algebra.lmul k (k ⊗[ℚ] E) (1 ⊗ₜ c) :=
      LinearMap.ext fun z ↦ by simp [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply]
    rw [DistribSMul.toLinearMap_prod, hmul, ← Algebra.trace_apply (R := k) (S := k ⊗[ℚ] E) (1 ⊗ₜ c),
      Algebra.trace_baseChange_tmul]
    ext
    simp only [LinearMap.trace_prodMap', IntermediateField.coe_add]
    rw [hV, hV', typeTrace_add_typeTrace_star_eq_trace]
    simp
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq (R := ℚ) (V := V × V') (W := k ⊗[ℚ] E)
    (Module.toModuleEnd k (S := E) (V × V')).toRatAlgHom
    (Module.toModuleEnd k (S := E) (k ⊗[ℚ] E)).toRatAlgHom fun c ↦ by
      simpa only [RingHom.toRatAlgHom_apply, Module.toModuleEnd_apply] using htr c
  refine ⟨e, fun c v ↦ ?_⟩
  simpa only [RingHom.toRatAlgHom_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply] using he c v

/-- *The reflex norms of a CM type and of its complementary type multiply to the norm.* For a CM
type {lean}`Φ` on a number field {lean}`E` and a subfield $`k \subseteq \mathbb{C}` containing the
reflex field, $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = \operatorname{Nm}_{k/\mathbb{Q}}(a)`. If
{lean}`k` has infinite degree, both sides are the junk value $`1`. -/
theorem reflexNorm_mul_reflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : k) :
    Φ.reflexNorm hk a * (star Φ).reflexNorm (reflexField_star Φ ▸ hk) a =
      algebraMap ℚ E (Algebra.norm ℚ a) := by
  by_cases hfin : FiniteDimensional ℚ k
  swap
  · rw [reflexNorm_eq_one_of_not_finiteDimensional hfin,
      reflexNorm_eq_one_of_not_finiteDimensional hfin,
      Algebra.norm_eq_one_of_not_module_finite hfin, mul_one, map_one]
  -- Representations `V` and `V'` with the type traces of `Φ` and `ιΦ`, computing the reflex norms.
  obtain ⟨V, _, _, _, _, _, _, _, hV, hVfin, hN⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  obtain ⟨V', _, _, _, _, _, _, _, hV', hV'fin, hN'⟩ :=
    (star Φ).exists_reflexNorm_eq_smulDet (reflexField_star Φ ▸ hk)
  -- Compare determinants: the product of the reflex norms on `V ⊕ V'`, the norm on `k ⊗_ℚ E`.
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_star Φ hV hV'
  have := hVfin.2 hfin
  have := hV'fin.2 hfin
  rw [hN, hN', ← smulDet_prod, smulDet_congr e he, smulDet_tensorProduct]

/-- *The reflex norms on {lean}`R`-points of a CM type and of its complementary type multiply to the
norm.* For a CM type {lean}`Φ` on a number field {lean}`E`, a subfield $`k \subseteq \mathbb{C}` of
finite degree containing the reflex field and a commutative $`\mathbb{Q}`-algebra {lean}`R`,
$`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = 1 \otimes \operatorname{Nm}_{R \otimes_{\mathbb{Q}} k / R}(a)`
in $`E \otimes_{\mathbb{Q}} R` for $`a \in k \otimes_{\mathbb{Q}} R`, where {lean}`a` is read in
$`R \otimes_{\mathbb{Q}} k` through {name}`Algebra.TensorProduct.comm`. -/
theorem reflexNormBaseChange_mul_reflexNormBaseChange_star [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    Φ.reflexNormBaseChange hk R a * (star Φ).reflexNormBaseChange (reflexField_star Φ ▸ hk) R a =
      (1 : E) ⊗ₜ Algebra.norm R (Algebra.TensorProduct.comm ℚ k R a) := by
  -- As on rational points, with the determinants after base change to `R`.
  obtain ⟨V, _, _, _, _, _, _, _, hV, hVfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  obtain ⟨V', _, _, _, _, _, _, _, hV', hV'fin, -⟩ :=
    (star Φ).exists_reflexNorm_eq_smulDet (reflexField_star Φ ▸ hk)
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_star Φ hV hV'
  have := hVfin.2 ‹_›
  have := hV'fin.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    reflexNormBaseChange_eq_smulDetBaseChange (star Φ) _ R V' hV', ← smulDetBaseChange_prod,
    smulDetBaseChange_congr e he, smulDetBaseChange_tensorProduct]

/-- *Milne's identity for the reflex norm of a CM field.* For a CM type {lean}`Φ` on a CM field
{lean}`E` and a subfield $`k \subseteq \mathbb{C}` containing the reflex field,
$`N_{k,\Phi}(a) \cdot \iota_E(N_{k,\Phi}(a)) = \operatorname{Nm}_{k/\mathbb{Q}}(a)`, where
$`\iota_E` is complex conjugation of {lean}`E`. -/
theorem reflexNorm_mul_complexConj_reflexNorm [NumberField.IsCMField E] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : k) :
    Φ.reflexNorm hk a * NumberField.IsCMField.complexConj E (Φ.reflexNorm hk a) =
      algebraMap ℚ E (Algebra.norm ℚ a) := by
  rw [← reflexNorm_star_apply_complexConj, reflexNorm_mul_reflexNorm_star]

/-- *The reflex norm on {lean}`R`-points of the complementary type.* If a ring automorphism
{lean}`σ` of a number field {lean}`E` satisfies $`\varphi \circ \sigma = \iota \circ \varphi` for
every complex embedding $`\varphi`, then
$`N_{k,\iota\Phi}(a) = (\sigma^{-1} \otimes \operatorname{id})(N_{k,\Phi}(a))` for
$`a \in k \otimes_{\mathbb{Q}} R`, {lean}`k` of finite degree. -/
theorem reflexNormBaseChange_star_apply [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (σ : E ≃+* E) (hσ : ∀ φ : E →+* ℂ, φ.comp σ.toRingHom = star φ)
    (R : Type*) [CommRing R] [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    (star Φ).reflexNormBaseChange (reflexField_star Φ ▸ hk) R a =
      Algebra.TensorProduct.map (σ.toRatAlgEquiv.symm : E →ₐ[ℚ] E) (AlgHom.id ℚ R)
        (Φ.reflexNormBaseChange hk R a) := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hVfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  obtain ⟨V', _, _, _, _, _, _, _, hV', -, -⟩ :=
    (star Φ).exists_reflexNorm_eq_smulDet (reflexField_star Φ ▸ hk)
  have := hVfin.2 ‹_›
  -- Twisted by `σ`, `V` has the type trace of `ιΦ`: `typeTrace_Φ(σ c) = typeTrace_{ιΦ}(c)`.
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq_typeTrace (star Φ) k
    (Module.toModuleEnd k (S := E) V') ((Module.toModuleEnd k (S := E) V).comp σ.toRingHom)
    hV' fun c ↦ (hV (σ c)).trans (typeTrace_star_eq_typeTrace_apply Φ hσ c).symm
  have he' (c : E) (v : V') : e (c • v) = σ c • e v := by
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply] using he c v
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    reflexNormBaseChange_eq_smulDetBaseChange (star Φ) _ R V' hV']
  exact smulDetBaseChange_eq_map_symm_of_map_smul σ.toRatAlgEquiv e he' a

/-- *The reflex norm on {lean}`R`-points of the complementary type of a CM field* is the complex
conjugate of the reflex norm:
$`N_{k,\iota\Phi} = (\iota_E \otimes \operatorname{id}) \circ N_{k,\Phi}` on
$`k \otimes_{\mathbb{Q}} R`. -/
theorem reflexNormBaseChange_star_apply_complexConj [NumberField.IsCMField E]
    [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R]
    [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    (star Φ).reflexNormBaseChange (reflexField_star Φ ▸ hk) R a =
      complexConjBaseChange E R (Φ.reflexNormBaseChange hk R a) := by
  rw [complexConjBaseChange_def, reflexNormBaseChange_star_apply Φ hk
    (NumberField.IsCMField.complexConj E).toRingEquiv
    (fun φ ↦ RingHom.ext fun x ↦ by simp [RingHom.star_apply])]
  congr 2
  ext x
  apply (NumberField.IsCMField.complexConj E).injective
  simp

/-- *Milne's identity for the reflex norm of a CM field on {lean}`R`-points.* For a CM type
{lean}`Φ` on a CM field {lean}`E`, a subfield $`k \subseteq \mathbb{C}` of finite degree containing
the reflex field and a commutative $`\mathbb{Q}`-algebra {lean}`R`,
$`N_{k,\Phi}(a) \cdot (\iota_E \otimes \operatorname{id})(N_{k,\Phi}(a)) = 1 \otimes \operatorname{Nm}_{R \otimes_{\mathbb{Q}} k / R}(a)`
for $`a \in k \otimes_{\mathbb{Q}} R`. -/
theorem reflexNormBaseChange_mul_complexConjBaseChange [NumberField.IsCMField E]
    [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R]
    [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    Φ.reflexNormBaseChange hk R a *
        complexConjBaseChange E R (Φ.reflexNormBaseChange hk R a) =
      (1 : E) ⊗ₜ Algebra.norm R (Algebra.TensorProduct.comm ℚ k R a) := by
  rw [← reflexNormBaseChange_star_apply_complexConj,
    reflexNormBaseChange_mul_reflexNormBaseChange_star]

end Field

end CMType

end TauCeti
