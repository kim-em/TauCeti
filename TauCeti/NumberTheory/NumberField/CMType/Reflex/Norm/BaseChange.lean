/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm on points in a $`\mathbb{Q}`-algebra

Let $`E` be a finite-dimensional formally unramified $`\mathbb{Q}`-algebra, such as a number field
or a finite product of CM fields, $`\Phi` a CM type on $`E`, and $`k \subseteq \mathbb{C}` a
subfield containing the reflex field $`E^*`. Let $`V` be the representation of $`E` over $`k` with
the type trace ({name}`TauCeti.CMType.exists_trace_eq_typeTrace`). For a commutative
$`\mathbb{Q}`-algebra $`R`, Milne defines the reflex norm on $`R`-points

$`N_{k,\Phi}(a) = \det_{E \otimes_{\mathbb{Q}} R}(a \mid V \otimes_{\mathbb{Q}} R)`, for
$`a \in (k \otimes_{\mathbb{Q}} R)^\times`,

a homomorphism $`(k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times`,
functorial in $`R` and independent of $`V`, hence a morphism of tori
$`\operatorname{Res}_{k/\mathbb{Q}} \mathbb{G}_m \to \operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`
(Milne, _Complex Multiplication_, p.16). Here $`V \otimes_{\mathbb{Q}} R` is written
$`(E \otimes_{\mathbb{Q}} R) \otimes_E V`, on which $`k \otimes_{\mathbb{Q}} R` acts through
{name}`TauCeti.baseChangeSMulAlgHom`.

## Main definitions

* {forward}`TauCeti.CMType.reflexNormBaseChange` Φ hk R: $`N_{k,\Phi}`, a monoid homomorphism from
  $`k \otimes_{\mathbb{Q}} R` to $`E \otimes_{\mathbb{Q}} R`, the determinant
  {name}`TauCeti.smulDetBaseChange` on the representation with the type trace chosen by
  {name}`TauCeti.CMType.exists_trace_eq_typeTrace`.
* {forward}`TauCeti.CMType.reflexNormUnits` Φ hk R: its restriction a monoid homomorphism from
  $`(k \otimes_{\mathbb{Q}} R)^\times` to $`(E \otimes_{\mathbb{Q}} R)^\times`.
* {forward}`TauCeti.CMType.reflexNormUnitsCongr` Φ hk eK eE: the restriction to units transported
  along identifications $`\mathit{eK} : k \otimes_{\mathbb{Q}} R \simeq S` and
  $`\mathit{eE} : E \otimes_{\mathbb{Q}} R \simeq T`, such as the base changes of adeles.

## Main results

* {forward}`TauCeti.CMType.reflexNormBaseChange_eq_smulDetBaseChange`: $`N_{k,\Phi}` is the
  determinant on $`(E \otimes_{\mathbb{Q}} R) \otimes_E V` for every finite-dimensional
  representation $`V` with the type trace, so it does not depend on the choice of $`V`.
* {forward}`TauCeti.CMType.reflexNormBaseChange_tmul_one`: for a number field $`E` and $`k` of
  finite degree, $`N_{k,\Phi}(a \otimes 1) = N_{k,\Phi}(a) \otimes 1`, so on $`R = \mathbb{Q}` it is
  the reflex norm on rational points {name}`TauCeti.CMType.reflexNorm`.
* {forward}`TauCeti.CMType.reflexNormBaseChange_map`, {forward}`TauCeti.CMType.reflexNormUnits_map`:
  for a number field $`E` and $`k` of finite degree, $`N_{k,\Phi}` is natural in $`R`.
* {forward}`TauCeti.CMType.reflexNormUnitsCongr_algebraMap`: on the image of $`a \in k^x` the
  transported reflex norm is the image of $`N_{k,\Phi}(a)`.
* {forward}`TauCeti.CMType.reflexNormUnitsCongr_map`: the transported reflex norm is natural in
  $`R`.

## References

* J. S. Milne, _Complex Multiplication_, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

section FormallyUnramified

variable {E : Type*} [CommRing E] [Finite (E →+* ℂ)] [Algebra ℚ E] [Module.Finite ℚ E]
  [Algebra.FormallyUnramified ℚ E] {k : IntermediateField ℚ ℂ}

/-- *Uniqueness of the determinant after base change.* Any two finite-dimensional representations of
{lean}`E` over $`k \subseteq \mathbb{C}` with the type trace of {lean}`Φ` have the same determinant
of the scalar action after base change to a commutative $`\mathbb{Q}`-algebra {lean}`R`. -/
theorem smulDetBaseChange_eq_of_trace_eq (Φ : CMType E)
    {V W : Type*} [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [Module ℚ V] [IsScalarTower ℚ E V] [IsScalarTower ℚ k V]
    [AddCommGroup W] [Module E W] [Module k W] [SMulCommClass E k W]
    [FiniteDimensional k W] [Module ℚ W] [IsScalarTower ℚ E W] [IsScalarTower ℚ k W]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) =
      Φ.typeTrace c)
    (hW : ∀ c : E, (LinearMap.trace k W (DistribSMul.toLinearMap k W c) : ℂ) =
      Φ.typeTrace c) (R : Type*) [CommRing R] [Algebra ℚ R] :
    smulDetBaseChange ℚ E k V R = smulDetBaseChange ℚ E k W R := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq_typeTrace Φ k (Module.toModuleEnd k V)
    (Module.toModuleEnd k W) hV hW
  exact smulDetBaseChange_congr e he

/-- *The reflex norm on {lean}`R`-points*
$`N_{k,\Phi} : k \otimes_{\mathbb{Q}} R \to E \otimes_{\mathbb{Q}} R` of a CM type {lean}`Φ` on
{lean}`E`, for a subfield $`k \subseteq \mathbb{C}` containing the reflex field and a commutative
$`\mathbb{Q}`-algebra {lean}`R`:
$`a \mapsto \det_{E \otimes_{\mathbb{Q}} R}(a \mid V \otimes_{\mathbb{Q}} R)` on the representation
$`V` of {lean}`E` over {lean}`k` with the type trace chosen by
{name}`TauCeti.CMType.exists_trace_eq_typeTrace`. It is the determinant on every such representation
({forward}`TauCeti.CMType.reflexNormBaseChange_eq_smulDetBaseChange`). -/
noncomputable def reflexNormBaseChange (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] : k ⊗[ℚ] R →* E ⊗[ℚ] R :=
  let n := (Φ.exists_trace_eq_typeTrace hk).choose
  let ρ : E →+* Module.End k (Fin n → k) := (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose
  letI := Module.compHom (Fin n → k) ρ
  haveI := SMul.comp.smulCommClass (α := Fin n → k) (β := k) ρ
  smulDetBaseChange ℚ E k (Fin n → k) R

/-- *The reflex norm on {lean}`R`-points is the determinant on any representation with the type
trace.* For every finite-dimensional representation {lean}`V` of {lean}`E` over {lean}`k` with
$`\operatorname{Tr}_k(c \mid V) = \operatorname{typeTrace}_\Phi(c)`,
$`N_{k,\Phi}(a) = \det_{E \otimes_{\mathbb{Q}} R}(a \mid V \otimes_{\mathbb{Q}} R)`. -/
theorem reflexNormBaseChange_eq_smulDetBaseChange (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (R : Type*) [CommRing R] [Algebra ℚ R]
    (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [Module ℚ V] [IsScalarTower ℚ E V] [IsScalarTower ℚ k V]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) =
      Φ.typeTrace c) :
    Φ.reflexNormBaseChange hk R = smulDetBaseChange ℚ E k V R := by
  -- The choices made in the definition of `reflexNormBaseChange`.
  let n := (Φ.exists_trace_eq_typeTrace hk).choose
  let ρ : E →+* Module.End k (Fin n → k) := (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose
  have hρ : ∀ c, (LinearMap.trace k (Fin n → k) (ρ c) : ℂ) = Φ.typeTrace c :=
    (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose_spec
  let := Module.compHom (Fin n → k) ρ
  have := SMul.comp.smulCommClass (α := Fin n → k) (β := k) ρ
  refine smulDetBaseChange_eq_of_trace_eq Φ (fun c ↦ ?_) hV R
  rw [DistribSMul.toLinearMap_compHom]
  exact hρ c

/-- *The reflex norm on {lean}`R`-points of units*
$`N_{k,\Phi} : (k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times`, the
restriction of {name}`TauCeti.CMType.reflexNormBaseChange` to units. -/
noncomputable def reflexNormUnits (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] : (k ⊗[ℚ] R)ˣ →* (E ⊗[ℚ] R)ˣ :=
  Units.map (Φ.reflexNormBaseChange hk R)

@[simp]
theorem coe_reflexNormUnits_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] (a : (k ⊗[ℚ] R)ˣ) :
    (Φ.reflexNormUnits hk R a : E ⊗[ℚ] R) = Φ.reflexNormBaseChange hk R a :=
  (rfl)

/-- *The reflex norm on {lean}`R`-points, transported along identifications*
$`k \otimes_{\mathbb{Q}} R \simeq S` and $`E \otimes_{\mathbb{Q}} R \simeq T`: the map
{lean}`Sˣ →* Tˣ` conjugate to {lean}`TauCeti.CMType.reflexNormUnits Φ hk R`. With {lean}`R` the
adeles, infinite adeles or finite adeles of $`\mathbb{Q}` and {lean}`S`, {lean}`T` those of
{lean}`k` and {lean}`E`, it is the reflex norm on ideles, infinite ideles or finite ideles. -/
noncomputable def reflexNormUnitsCongr (Φ : CMType E) (hk : Φ.reflexField ≤ k) {R S T : Type*}
    [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra k S] [CommRing T] [Algebra E T]
    (eK : k ⊗[ℚ] R ≃ₐ[k] S) (eE : E ⊗[ℚ] R ≃ₐ[E] T) : Sˣ →* Tˣ :=
  (Units.mapEquiv eE.toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk R).comp (Units.mapEquiv eK.symm.toMulEquiv).toMonoidHom)

/-- The transported reflex norm is the reflex norm on {lean}`R`-points, conjugated by the
identifications. -/
theorem coe_reflexNormUnitsCongr_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S T : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra k S] [CommRing T]
    [Algebra E T] (eK : k ⊗[ℚ] R ≃ₐ[k] S) (eE : E ⊗[ℚ] R ≃ₐ[E] T) (a : Sˣ) :
    (Φ.reflexNormUnitsCongr hk eK eE a : T) = eE (Φ.reflexNormBaseChange hk R (eK.symm a)) := by
  simp [reflexNormUnitsCongr]

end FormallyUnramified

section Field

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ}

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The reflex norm on {lean}`R`-points extends the reflex norm on rational points.* For a number
field {lean}`E` and {lean}`k` of finite degree, $`N_{k,\Phi}(a \otimes 1) = N_{k,\Phi}(a) \otimes 1`
for $`a \in k`. -/
@[simp]
theorem reflexNormBaseChange_tmul_one [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R] (a : k) :
    Φ.reflexNormBaseChange hk R (a ⊗ₜ 1) = Φ.reflexNorm hk a ⊗ₜ 1 := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, hN⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have := hfin.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV, hN, smulDetBaseChange_tmul_one]

/-- *Naturality of the reflex norm on {lean}`R`-points.* For a number field {lean}`E`, {lean}`k` of
finite degree and a $`\mathbb{Q}`-algebra homomorphism $`\varphi : R \to S`,
$`(id \otimes \varphi)(N_{k,\Phi}(a)) = N_{k,\Phi}((id \otimes \varphi)(a))`. -/
theorem reflexNormBaseChange_map [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (a : k ⊗[ℚ] R) :
    Algebra.TensorProduct.map (AlgHom.id ℚ E) φ (Φ.reflexNormBaseChange hk R a) =
      Φ.reflexNormBaseChange hk S (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ a) := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have := hfin.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    reflexNormBaseChange_eq_smulDetBaseChange Φ hk S V hV, smulDetBaseChange_map]

/-- *Naturality of the reflex norm on units.* For a number field {lean}`E`, {lean}`k` of finite
degree and a $`\mathbb{Q}`-algebra homomorphism $`\varphi : R \to S`, the reflex norms on
$`(k \otimes_{\mathbb{Q}} R)^\times` and $`(k \otimes_{\mathbb{Q}} S)^\times` are intertwined by
$`id \otimes \varphi`. -/
theorem reflexNormUnits_map [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) :
    (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) φ).toMonoidHom).comp
        (Φ.reflexNormUnits hk R) =
      (Φ.reflexNormUnits hk S).comp
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ).toMonoidHom) := by
  ext a
  simpa using reflexNormBaseChange_map Φ hk φ a

/-- *The transported reflex norm on rational points.* For $`a \in k^x`, the transported reflex
norm of the image of {lean}`a` in {lean}`S` is the image of $`N_{k,\Phi}(a)` in {lean}`T`. -/
@[simp]
theorem reflexNormUnitsCongr_algebraMap [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) {R S T : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra E T] (eK : k ⊗[ℚ] R ≃ₐ[k] S) (eE : E ⊗[ℚ] R ≃ₐ[E] T)
    (a : kˣ) :
    (Φ.reflexNormUnitsCongr hk eK eE (Units.map (algebraMap k S : k →* S) a) : T) =
      algebraMap E T (Φ.reflexNorm hk a) := by
  have h := eE.commutes (Φ.reflexNorm hk a)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hK : eK.symm (algebraMap k S a) = (a : k) ⊗ₜ[ℚ] (1 : R) := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [coe_reflexNormUnitsCongr_apply, Units.coe_map, MonoidHom.coe_ofClass, hK,
    reflexNormBaseChange_tmul_one, h]

/-- *Naturality of the transported reflex norm.* Let $`\varphi : R \to R'` be a
$`\mathbb{Q}`-algebra homomorphism and {lean}`fK : S → S'`, {lean}`fE : T → T'` monoid homomorphisms
that the identifications $`k \otimes_{\mathbb{Q}} R \simeq S`,
$`k \otimes_{\mathbb{Q}} R' \simeq S'` and $`E \otimes_{\mathbb{Q}} R \simeq T`,
$`E \otimes_{\mathbb{Q}} R' \simeq T'` carry to $`id \otimes \varphi`. Then the transported reflex
norms on $`S^x` and $`S'^x` are intertwined by {lean}`fK` and {lean}`fE`. -/
theorem reflexNormUnitsCongr_map [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S T R' S' T' : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra k S] [CommRing T]
    [Algebra E T] [CommRing R'] [Algebra ℚ R'] [CommRing S'] [Algebra k S'] [CommRing T']
    [Algebra E T'] {eK : k ⊗[ℚ] R ≃ₐ[k] S} {eE : E ⊗[ℚ] R ≃ₐ[E] T}
    {eK' : k ⊗[ℚ] R' ≃ₐ[k] S'} {eE' : E ⊗[ℚ] R' ≃ₐ[E] T'} (φ : R →ₐ[ℚ] R') {fK : S →* S'}
    {fE : T →* T'}
    (hK : ∀ y, fK (eK y) = eK' (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ y))
    (hE : ∀ y, fE (eE y) = eE' (Algebra.TensorProduct.map (AlgHom.id ℚ E) φ y)) (a : Sˣ) :
    fE (Φ.reflexNormUnitsCongr hk eK eE a) =
      (Φ.reflexNormUnitsCongr hk eK' eE' (Units.map fK a) : T') := by
  have ha : Algebra.TensorProduct.map (AlgHom.id ℚ k) φ (eK.symm a) = eK'.symm (fK a) := by
    rw [eK'.eq_symm_apply, ← hK, AlgEquiv.apply_symm_apply]
  rw [coe_reflexNormUnitsCongr_apply, coe_reflexNormUnitsCongr_apply, hE,
    reflexNormBaseChange_map, ha, Units.coe_map]

end Field

end TauCeti.CMType
