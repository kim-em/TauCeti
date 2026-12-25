/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Field
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.LinearAlgebra.Determinant.SMul
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Representation
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm on rational points

Let $`E` be a finite-dimensional formally unramified $`\mathbb{Q}`-algebra, such as a number field
or a finite product of CM fields, $`\Phi` a CM type on $`E`, and $`k \subseteq \mathbb{C}` a
subfield containing the reflex field $`E^*`. By Milne, _Complex Multiplication_, Proposition 1.21,
$`E` has a representation $`V` on a finite-dimensional $`k`-vector space with trace the type trace,
$`\operatorname{Tr}_k(a \mid V) = \operatorname{typeTrace}_\Phi(a)`, unique up to isomorphism
({name}`TauCeti.CMType.exists_trace_eq_typeTrace`,
{name}`TauCeti.CMType.exists_linearEquiv_of_trace_eq_typeTrace`). The actions of $`E` and $`k` on
$`V` commute, so $`k` acts on $`V` by $`E`-linear maps, and the *reflex norm*
$`N_{k,\Phi}(a) = \det_E(a | V)` is a multiplicative map $`k \to E` (Milne, _Complex
Multiplication_, p.16). Milne defines
$`N_{k,\Phi} : (k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times` for a number
field $`k` and every $`\mathbb{Q}`-algebra $`R`; this file treats $`R = \mathbb{Q}`. The definition
accepts any $`k`, but if $`[k : \mathbb{Q}]` is infinite then $`V` is not finitely generated over
$`E` and the determinant is the junk value $`1`.

* {forward}`TauCeti.CMType.smulDet_eq_smulDet_of_trace_eq`: any two finite-dimensional
  representations with the type trace have the same determinant of the scalar action
  {name}`TauCeti.smulDet`.
* {forward}`TauCeti.CMType.reflexNorm`, applied to a CM type $`\Phi` whose reflex field lies in
  $`k`: $`N_{k,\Phi}`, the determinant on the representation with the type trace chosen by
  {name}`TauCeti.CMType.exists_trace_eq_typeTrace`.
* {forward}`TauCeti.CMType.reflexNorm_eq_smulDet`: $`N_{k,\Phi}` is the determinant on any
  finite-dimensional representation with the type trace, so it does not depend on the choice of
  $`V`; {forward}`TauCeti.CMType.reflexNorm_eq_smulDet_compHom` states this for $`E` acting through
  a ring homomorphism $`\rho` from $`E` to $`\operatorname{End}_k(V)`.
* {forward}`TauCeti.CMType.exists_reflexNorm_eq_smulDet`: $`N_{k,\Phi}` is the determinant on a
  representation with the type trace that is finitely generated over $`E` exactly when $`k` has
  finite degree.
* {forward}`TauCeti.CMType.reflexNorm_eq_one_of_not_finiteDimensional`: $`N_{k,\Phi}` is the junk
  value $`1` if $`k` has infinite degree.
* {forward}`TauCeti.CMType.reflexNorm_apply_of_coe_eq_singleton`: for a one-element type
  $`\Phi = \{\varphi\}` on a number field, $`N_{\Phi}(\varphi c) = c`.
* {forward}`TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`: for a number field $`E` and a
  subfield $`k \subseteq \mathbb{C}` containing $`E^*`,
  $`N_{k,\Phi} = N_{\Phi} \circ \operatorname{Nm}_{k/E^*}`, where $`N_{\Phi} = N_{E^*,\Phi}` (Milne,
  _Complex Multiplication_, Proposition 1.23). If $`V` is the representation of $`E` over $`E^*`
  with the type trace, then $`k \otimes_{E^*} V` is a representation over $`k` with the type trace
  ({forward}`TauCeti.CMType.trace_baseChangeModule_eq_typeTrace`), and the determinants over $`E` on
  these are compared by {name}`TauCeti.smulDet_baseChange`.

## References

* J. S. Milne, _Complex Multiplication_, §1, Proposition 1.21, p.15, and p.16, Proposition 1.23,
  p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

section FormallyUnramified

variable {E : Type*} [CommRing E] [Finite (E →+* ℂ)] [Algebra ℚ E] [Module.Finite ℚ E]
  [Algebra.FormallyUnramified ℚ E] {k : IntermediateField ℚ ℂ}

/-- *Uniqueness of the determinant.* Any two finite-dimensional representations of {lean}`E` over
$`k \subseteq \mathbb{C}` with the type trace of {lean}`Φ` have the same determinant of the scalar
action. -/
theorem smulDet_eq_smulDet_of_trace_eq (Φ : CMType E)
    {V W : Type*} [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module E W] [Module k W] [SMulCommClass E k W]
    [FiniteDimensional k W]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) =
      Φ.typeTrace c)
    (hW : ∀ c : E, (LinearMap.trace k W (DistribSMul.toLinearMap k W c) : ℂ) =
      Φ.typeTrace c) :
    smulDet E k V = smulDet E k W := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq_typeTrace Φ k (Module.toModuleEnd k V)
    (Module.toModuleEnd k W) hV hW
  exact smulDet_congr e he

/-- *The reflex norm* $`N_{k,\Phi} : k \to E` of a CM type {lean}`Φ` on {lean}`E`, for a subfield
$`k \subseteq \mathbb{C}` containing the reflex field: $`a \mapsto \det_E(a | V)` on the
representation $`V` of {lean}`E` over {lean}`k` with the type trace chosen by
{name}`TauCeti.CMType.exists_trace_eq_typeTrace`. It is the determinant on every such representation
({forward}`TauCeti.CMType.reflexNorm_eq_smulDet`).

Milne defines $`N_{k,\Phi}` for a number field {lean}`k`. If {lean}`k` has infinite degree over
$`\mathbb{Q}`, then $`V` is not finitely generated over {lean}`E`, so {name}`LinearMap.det` and
hence {lean}`reflexNorm Φ hk` take the junk value $`1`. -/
noncomputable def reflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) : k →* E :=
  let n := (Φ.exists_trace_eq_typeTrace hk).choose
  let ρ : E →+* Module.End k (Fin n → k) := (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose
  letI := Module.compHom (Fin n → k) ρ
  haveI := SMul.comp.smulCommClass (α := Fin n → k) (β := k) ρ
  smulDet E k (Fin n → k)

/-- *The reflex norm is the determinant on any representation with the type trace.* For every
finite-dimensional representation {lean}`V` of {lean}`E` over {lean}`k` with
$`\operatorname{Tr}_k(c \mid V) = \operatorname{typeTrace}_\Phi(c)`,
$`N_{k,\Phi}(a) = \det_E(a | V)`. -/
theorem reflexNorm_eq_smulDet (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) =
      Φ.typeTrace c) :
    Φ.reflexNorm hk = smulDet E k V := by
  -- The choices made in the definition of `reflexNorm`: `E` acts on `Fin n → k` through `ρ`,
  -- whose trace is the type trace.
  let n := (Φ.exists_trace_eq_typeTrace hk).choose
  let ρ : E →+* Module.End k (Fin n → k) := (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose
  have hρ : ∀ c, (LinearMap.trace k (Fin n → k) (ρ c) : ℂ) = Φ.typeTrace c :=
    (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose_spec
  let := Module.compHom (Fin n → k) ρ
  have := SMul.comp.smulCommClass (α := Fin n → k) (β := k) ρ
  -- With these instances, `reflexNorm Φ hk` unfolds by definition to `smulDet E k (Fin n → k)`,
  -- which `smulDet_eq_smulDet_of_trace_eq` compares with `smulDet E k V`.
  refine smulDet_eq_smulDet_of_trace_eq Φ (fun c ↦ ?_) hV
  rw [DistribSMul.toLinearMap_compHom]
  exact hρ c

/-- *The reflex norm on a representation given by a ring homomorphism.* If
$`\rho : E \to \operatorname{End}_k(V)` has trace the type trace, then
$`N_{k,\Phi}(a) = \det_E(a | V)` for the action of {lean}`E` on {lean}`V` through {lean}`ρ`. -/
theorem reflexNorm_eq_smulDet_compHom (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : E →+* Module.End k V)
    (hρ : ∀ c : E, (LinearMap.trace k V (ρ c) : ℂ) = Φ.typeTrace c) :
    Φ.reflexNorm hk =
      letI := Module.compHom V ρ
      haveI := SMul.comp.smulCommClass (α := V) (β := k) ρ
      smulDet E k V := by
  let := Module.compHom V ρ
  have := SMul.comp.smulCommClass (α := V) (β := k) ρ
  refine reflexNorm_eq_smulDet Φ hk V fun c ↦ ?_
  rw [DistribSMul.toLinearMap_compHom]
  exact hρ c

end FormallyUnramified

section FiniteEmbeddings

variable {E : Type*} [CommRing E] [Finite (E →+* ℂ)]

attribute [local instance] baseChangeModule smulCommClass_baseChangeModule in
/-- *The base change of a representation with the type trace.* If {lean}`V` is a finite-dimensional
representation of {lean}`E` over the reflex field $`E^*` with the type trace, then so is
$`k \otimes_{E^*} V` over a subfield $`k \subseteq \mathbb{C}` containing $`E^*`. -/
theorem trace_baseChangeModule_eq_typeTrace (Φ : CMType E) {k : IntermediateField ℚ ℂ}
    (hk : Φ.reflexField ≤ k) {V : Type*} [AddCommGroup V] [Module Φ.reflexField V] [Module E V]
    [SMulCommClass E Φ.reflexField V] [FiniteDimensional Φ.reflexField V]
    (hV : ∀ c : E, (LinearMap.trace Φ.reflexField V
      (DistribSMul.toLinearMap Φ.reflexField V c) : ℂ) = Φ.typeTrace c) (c : E) :
    letI := (IntermediateField.inclusion hk).toRingHom.toAlgebra
    (LinearMap.trace k (k ⊗[Φ.reflexField] V)
      (DistribSMul.toLinearMap k (k ⊗[Φ.reflexField] V) c) : ℂ) = Φ.typeTrace c := by
  let := (IntermediateField.inclusion hk).toRingHom.toAlgebra
  rw [toLinearMap_baseChangeModule, LinearMap.trace_baseChange, ← hV,
    RingHom.algebraMap_toAlgebra]
  exact IntermediateField.coe_inclusion hk _

end FiniteEmbeddings

section Field

variable {E : Type*} [Field E] [NumberField E]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *A representation computing the reflex norm.* For a CM type {lean}`Φ` on a number field
{lean}`E` and a subfield $`k \subseteq \mathbb{C}` containing the reflex field, there is a
representation $`V` of {lean}`E` over {lean}`k` with the type trace on which $`N_{k,\Phi}` is the
determinant. $`V` is finitely generated over {lean}`E` exactly when {lean}`k` has finite degree over
$`\mathbb{Q}`. -/
theorem exists_reflexNorm_eq_smulDet {k : IntermediateField ℚ ℂ} (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module E V)
      (_ : SMulCommClass E k V) (_ : FiniteDimensional k V) (_ : Module ℚ V)
      (_ : IsScalarTower ℚ k V),
      (∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) ∧
        (Module.Finite E V ↔ FiniteDimensional ℚ k) ∧ Φ.reflexNorm hk = smulDet E k V := by
  obtain ⟨n, ρ, hρ⟩ := Φ.exists_trace_eq_typeTrace hk
  let V := Fin n → k
  let := Module.compHom V ρ
  have := SMul.comp.smulCommClass (α := V) (β := k) ρ
  have : IsScalarTower ℚ E V := ρ.toRatAlgHom.isScalarTower_compHom
  have hV (c : E) : (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c := by
    rw [DistribSMul.toLinearMap_compHom]
    exact hρ c
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hV, ⟨fun hE ↦ ?_, fun hfin ↦ ?_⟩, reflexNorm_eq_smulDet Φ hk V hV⟩
  · have : Module.Finite ℚ V := Module.Finite.trans E V
    -- `V ≠ 0`: the type traces of `Φ` and `ιΦ` at `1` add up to `[E : ℚ] ≠ 0`.
    obtain ⟨i⟩ : Nonempty (Fin n) := by
      refine Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero fun hn ↦ ?_)
      subst hn
      have h := Φ.typeTrace_add_typeTrace_star_eq_trace 1
      rw [typeTrace_star, ← hρ, ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap] at h
      exact (Module.finrank_pos (R := ℚ) (M := E)).ne' (by simpa using h.symm)
    exact Module.Finite.of_injective (LinearMap.single ℚ (fun _ : Fin n ↦ k) i)
      (Pi.single_injective (M := fun _ : Fin n ↦ k) i)
  · have : Module.Finite ℚ V := Module.Finite.trans k V
    exact Module.Finite.of_restrictScalars_finite ℚ E V

/-- *The junk value of the reflex norm.* If {lean}`k` has infinite degree over $`\mathbb{Q}`, the
reflex norm is $`1`: the representation with the type trace is nonzero, so it is not finitely
generated over {lean}`E`. -/
theorem reflexNorm_eq_one_of_not_finiteDimensional {k : IntermediateField ℚ ℂ}
    (hfin : ¬FiniteDimensional ℚ k) (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : k) :
    Φ.reflexNorm hk a = 1 := by
  obtain ⟨V, _, _, _, _, _, _, _, -, hV, hN⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have : SMulCommClass k E V := .symm E k V
  rw [hN, smulDet_apply, LinearMap.det_eq_one_of_not_module_finite (mt hV.1 hfin)]

/-- *The reflex norm of a one-element CM type.* If $`\Phi = \{\varphi\}` is a CM type on a number
field, as for an imaginary quadratic field, then $`N_{\Phi} = N_{E^*,\Phi}` inverts {lean}`φ`:
$`N_{\Phi}(\varphi c) = c`. -/
theorem reflexNorm_apply_of_coe_eq_singleton {Φ : CMType E} {φ : E →+* ℂ}
    (hΦ : (Φ : Set (E →+* ℂ)) = {φ}) {a : Φ.reflexField} {c : E} (ha : (a : ℂ) = φ c) :
    Φ.reflexNorm le_rfl a = c := by
  -- The representation with the type trace is `E*` itself, on which `E` acts through `φ`, and
  -- `E* = φ(E)`.
  have hrange := reflexField_eq_fieldRange_of_coe_eq_singleton hΦ
  have hmem (c : E) : φ c ∈ Φ.reflexField :=
    hrange ▸ AlgHom.mem_fieldRange.2 ⟨c, φ.toRatAlgHom_apply c⟩
  -- `E` acts on `E*` through `φ`.
  let ψ : E →+* Φ.reflexField := φ.codRestrict Φ.reflexField.toSubalgebra hmem
  have hψφ (c : E) : (ψ c : ℂ) = φ c := RingHom.codRestrict_apply _ _ hmem c
  let := Module.compHom Φ.reflexField ψ
  -- `Module.compHom` defines `c • v` as `ψ c * v`.
  have hψ (c : E) (v : Φ.reflexField) : c • v = ψ c * v := rfl
  have : SMulCommClass E Φ.reflexField Φ.reflexField :=
    ⟨fun c a v ↦ by simp only [hψ, smul_eq_mul, mul_left_comm (ψ c) a v]⟩
  -- Since `E* = φ(E)`, `E*` is one-dimensional over `E`.
  have hdim : Module.finrank E Φ.reflexField = 1 := by
    refine (finrank_eq_one_iff_of_ne_zero' (1 : Φ.reflexField) one_ne_zero).mpr fun w ↦ ?_
    obtain ⟨c', hc'⟩ := hrange.le w.prop
    refine ⟨c', Subtype.ext ?_⟩
    rw [hψ, mul_one, hψφ, ← hc', AlgHom.toRingHom_eq_coe, RingHom.toRatAlgHom_toRingHom]
  have htrace (c : E) : (LinearMap.trace Φ.reflexField Φ.reflexField
      (DistribSMul.toLinearMap Φ.reflexField Φ.reflexField c) : ℂ) = Φ.typeTrace c := by
    have h : DistribSMul.toLinearMap Φ.reflexField Φ.reflexField c = ψ c • LinearMap.id :=
      LinearMap.ext fun v ↦ hψ c v
    rw [h, map_smul, LinearMap.trace_id, Module.finrank_self, typeTrace_eq_of_coe_eq_singleton hΦ]
    simp [ψ]
  have hsmul (v : Φ.reflexField) : a • v = c • v := by
    rw [hψ, smul_eq_mul, show ψ c = a from Subtype.ext ((hψφ c).trans ha.symm)]
  rw [reflexNorm_eq_smulDet Φ le_rfl Φ.reflexField htrace, smulDet_eq_pow_of_smul_eq hsmul, hdim,
    pow_one]

attribute [local instance] baseChangeModule smulCommClass_baseChangeModule in
/-- *The reflex norm through the norm to the reflex field.* For a subfield $`k \subseteq \mathbb{C}`
containing the reflex field $`E^*`, $`N_{k,\Phi} = N_{\Phi} \circ \operatorname{Nm}_{k/E^*}`, where
$`N_{\Phi} = N_{E^*,\Phi}`. If {lean}`k` has infinite degree, both sides are the junk value $`1`. -/
theorem reflexNorm_apply_eq_reflexNorm_norm (Φ : CMType E) {k : IntermediateField ℚ ℂ}
    (hk : Φ.reflexField ≤ k) (a : k) :
    letI := (IntermediateField.inclusion hk).toRingHom.toAlgebra
    Φ.reflexNorm hk a = Φ.reflexNorm le_rfl (Algebra.norm Φ.reflexField a) := by
  let := (IntermediateField.inclusion hk).toRingHom.toAlgebra
  -- The representation `V` of `E` over `E*` with the type trace, and its base change to `k`.
  obtain ⟨V, _, _, _, _, _, _, _, hV, -, -⟩ := Φ.exists_reflexNorm_eq_smulDet le_rfl
  rw [reflexNorm_eq_smulDet Φ hk (k ⊗[Φ.reflexField] V)
      (Φ.trace_baseChangeModule_eq_typeTrace hk hV),
    reflexNorm_eq_smulDet Φ le_rfl V hV, smulDet_baseChange]

end Field

end TauCeti.CMType
