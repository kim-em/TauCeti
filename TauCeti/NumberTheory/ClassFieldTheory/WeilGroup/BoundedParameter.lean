/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded archimedean parameters

An $`n`-dimensional parameter of a group $`G`, such as the Weil groups
$`W_{\mathbb{C}} = \mathbb{C}^x` and
$`W_{\mathbb{R}} = \mathbb{C}^\times \sqcup j\mathbb{C}^\times`, is a homomorphism
$`r : G \to \operatorname{GL}_n(\mathbb{C})`. It is *bounded*
({forward}`TauCeti.ClassFieldTheory.IsBoundedParameter`) when its image is relatively compact in
$`\operatorname{GL}_n(\mathbb{C})`. For a parameter of $`\operatorname{GL}_n(\mathbb{R})` or
$`\operatorname{GL}_n(\mathbb{C})`, boundedness is the Weil-group counterpart of temperedness.
Boundedness asks for a relatively compact image, not merely for bounded eigenvalues of the
individual matrices: the parameter
$`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` of
$`W_{\mathbb{R}}` has every eigenvalue equal to $`1` and is not bounded
({forward}`TauCeti.ClassFieldTheory.WeilGroupReal.not_isBoundedParameter_logNormUnipotent`).

Since $`\mathbb{C}^x` has index two in $`W_{\mathbb{R}}`, a parameter of $`W_{\mathbb{R}}` is
bounded exactly when its restriction to $`W_{\mathbb{C}}` is
({forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isBoundedParameter_restrictComplex_iff`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.IsBoundedParameter` of $`r`: the image of $`r`, a monoid
  homomorphism from $`G` to $`\operatorname{GL}_n(\mathbb{C})`, is relatively compact.
* {forward_lean}`TauCeti.ClassFieldTheory.WeilGroupReal.restrictComplex r`: the restriction of a
  parameter of $`W_{\mathbb{R}}` to $`W_{\mathbb{C}} = \mathbb{C}^x`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.logNormUnipotent`: the continuous parameter
  $`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` of
  $`W_{\mathbb{R}}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.IsBoundedParameter.comp`: boundedness passes to the composite
  with a homomorphism into $`G`.
* {forward}`TauCeti.ClassFieldTheory.isBoundedParameter_of_compactSpace`: continuous parameters of
  compact groups are bounded.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isBoundedParameter_restrictComplex_iff`: a
  parameter of $`W_{\mathbb{R}}` is bounded exactly when its restriction to $`W_{\mathbb{C}}` is.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.not_isSemisimpleRepresentation_logNormUnipotent`:
  the unipotent parameter
  $`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` is not
  semisimple.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.not_isBoundedParameter_logNormUnipotent`: the
  unipotent parameter
  $`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` is not
  bounded.

## References

* A. W. Knapp, _Local Langlands correspondence: the archimedean case_, §3, pp.401–403.
-/

public section

open Matrix

namespace TauCeti.ClassFieldTheory

/-- An {lean}`n`-dimensional parameter $`r`, a monoid homomorphism from $`G` to
$`\operatorname{GL}_n(\mathbb{C})`, is *bounded* when its image is relatively compact in
$`\operatorname{GL}_n(\mathbb{C})`. This is stronger than asking each $`r(g)` to have eigenvalues of
absolute value one. -/
def IsBoundedParameter {G : Type*} [Group G] {n : ℕ} (r : G →* GL (Fin n) ℂ) : Prop :=
  IsCompact (closure (Set.range r))

theorem isBoundedParameter_iff {G : Type*} [Group G] {n : ℕ} (r : G →* GL (Fin n) ℂ) :
    IsBoundedParameter r ↔ IsCompact (closure (Set.range r)) :=
  Iff.rfl

/-- A bounded parameter stays bounded after composing with a homomorphism into the group. -/
theorem IsBoundedParameter.comp {G H : Type*} [Group G] [Group H] {n : ℕ}
    {r : G →* GL (Fin n) ℂ} (hr : IsBoundedParameter r) (f : H →* G) :
    IsBoundedParameter (r.comp f) :=
  hr.closure_of_subset ((Set.range_comp_subset_range f r).trans subset_closure)

/-- A continuous parameter of a compact group is bounded. -/
theorem isBoundedParameter_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {n : ℕ} {r : G →* GL (Fin n) ℂ} (hr : Continuous r) :
    IsBoundedParameter r :=
  (isCompact_range hr).closure

namespace WeilGroupReal

variable {n : ℕ}

/-- The restriction of a parameter of $`W_{\mathbb{R}}` to $`W_{\mathbb{C}} = \mathbb{C}^x`. -/
def restrictComplex (r : WeilGroupReal →* GL (Fin n) ℂ) : WeilGroupComplex →* GL (Fin n) ℂ :=
  r.comp includeComplex

@[simp]
theorem restrictComplex_apply (r : WeilGroupReal →* GL (Fin n) ℂ) (z : WeilGroupComplex) :
    restrictComplex r z = r (includeComplex z) :=
  (rfl)

/-- The restriction of a continuous parameter is continuous. -/
@[fun_prop]
theorem continuous_restrictComplex {r : WeilGroupReal →* GL (Fin n) ℂ} (hr : Continuous r) :
    Continuous (restrictComplex r) :=
  hr.comp continuous_includeComplex

/-- *Boundedness is detected on $`\mathbb{C}^x`.* A parameter of $`W_{\mathbb{R}}` is bounded
exactly when its restriction to $`W_{\mathbb{C}} = \mathbb{C}^x` is: the image of
$`W_{\mathbb{R}} = \mathbb{C}^\times \sqcup j\mathbb{C}^\times` is the union of the image of
$`\mathbb{C}^x` and its translate by {lean}`r j`. -/
@[simp]
theorem isBoundedParameter_restrictComplex_iff (r : WeilGroupReal →* GL (Fin n) ℂ) :
    IsBoundedParameter (restrictComplex r) ↔ IsBoundedParameter r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp includeComplex⟩
  set R := closure (Set.range (restrictComplex r))
  have hsub : Set.range r ⊆ R ∪ (fun x ↦ r j * x) '' R := by
    rintro _ ⟨w, rfl⟩
    rcases exists_includeComplex_or_j_mul w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact Or.inl (subset_closure ⟨z, rfl⟩)
    · exact Or.inr ⟨r (includeComplex z), subset_closure ⟨z, rfl⟩, (map_mul r _ _).symm⟩
  have hK : IsCompact (R ∪ (fun x ↦ r j * x) '' R) :=
    h.union (h.image (continuous_const.mul continuous_id))
  exact hK.closure_of_subset hsub

/-! ### A unipotent parameter with unbounded image -/

/-- The homomorphism {lean}`ℝˣ →* Multiplicative ℂ`, $`t \mapsto \log |t|`, written
{forward_lean}`Real.log t` because {name}`Real.log` already ignores the sign. -/
private noncomputable def logAbs : ℝˣ →* Multiplicative ℂ where
  toFun t := .ofAdd (Real.log (t : ℝ) : ℂ)
  map_one' := by simp
  map_mul' s t := by
    rw [Units.val_mul, Real.log_mul s.ne_zero t.ne_zero, Complex.ofReal_add, ofAdd_add]

private theorem logAbs_apply (t : ℝˣ) : logAbs t = .ofAdd (Real.log (t : ℝ) : ℂ) :=
  (rfl)

/-- *The parameter
$`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` of
$`W_{\mathbb{R}}`*: every $`w` acts by a unipotent matrix, with both eigenvalues $`1`, and the
parameter is continuous
({forward}`TauCeti.ClassFieldTheory.WeilGroupReal.continuous_logNormUnipotent`) but not bounded
({forward}`TauCeti.ClassFieldTheory.WeilGroupReal.not_isBoundedParameter_logNormUnipotent`). -/
noncomputable def logNormUnipotent : WeilGroupReal →* GL (Fin 2) ℂ :=
  GeneralLinearGroup.upperRightHom.toMonoidHom.comp (logAbs.comp norm)

/-- {lean}`logNormUnipotent w` is Mathlib's unipotent matrix
{name (full := Matrix.GeneralLinearGroup.upperRightHom)}`upperRightHom` applied to
$`\log|\operatorname{norm}(w)|`. -/
theorem logNormUnipotent_apply (w : WeilGroupReal) :
    logNormUnipotent w = GeneralLinearGroup.upperRightHom (Real.log (norm w : ℝ) : ℂ) := by
  simp [logNormUnipotent, logAbs_apply]

@[simp]
theorem coe_logNormUnipotent (w : WeilGroupReal) :
    (logNormUnipotent w : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, (Real.log (norm w : ℝ) : ℂ); 0, 1] := by
  simp [logNormUnipotent_apply, GeneralLinearGroup.upperRightHom_apply]

/-- The $`(0, 1)` entry of {lean}`logNormUnipotent w` is $`\log|\operatorname{norm}(w)|`. -/
theorem logNormUnipotent_apply_zero_one (w : WeilGroupReal) :
    (logNormUnipotent w : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (Real.log (norm w : ℝ) : ℂ) := by
  simp

/-- The parameter
$`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` is continuous.
-/
@[fun_prop]
theorem continuous_logNormUnipotent : Continuous logNormUnipotent := by
  rw [show ⇑logNormUnipotent = _ from funext logNormUnipotent_apply]
  exact GeneralLinearGroup.continuous_upperRightHom.comp <| Complex.continuous_ofReal.comp <|
    (Units.continuous_val.comp continuous_norm).log fun w ↦ (norm w).ne_zero

/-- *A unipotent parameter need not be bounded.* The parameter
$`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}` has both
eigenvalues $`1` at every $`w` but unbounded image, since $`\log|\operatorname{norm}(w)|` takes
every real value. -/
theorem not_isBoundedParameter_logNormUnipotent : ¬ IsBoundedParameter logNormUnipotent := by
  intro h
  -- the `(0, 1)` entry is bounded on the compact closure of the image
  obtain ⟨B, hB⟩ := (h.image (Units.continuous_val.matrix_elem 0 1)).isBounded.exists_norm_le
  obtain ⟨w, hw⟩ := norm_surjective (Units.mk0 (Real.exp (B + 1)) (Real.exp_pos _).ne')
  have := hB _ ⟨logNormUnipotent w, subset_closure ⟨w, rfl⟩, rfl⟩
  simp only [logNormUnipotent_apply_zero_one, hw, Units.val_mk0, Real.log_exp, Complex.norm_real,
    Real.norm_eq_abs] at this
  linarith [le_abs_self (B + 1)]

/-- *The unipotent parameter is not semisimple.* The line $`\mathbb{C} e_0` is stable under
$`w \mapsto \begin{pmatrix} 1 & \log|\operatorname{norm}(w)| \\ 0 & 1 \end{pmatrix}`, but has no
stable complement: a vector $`v` with $`v 1 \ne 0` is moved by $`v 1 \cdot e_0` by an element $`w`
with $`\log|\operatorname{norm}(w)| = 1`. -/
theorem not_isSemisimpleRepresentation_logNormUnipotent :
    ¬ Representation.IsSemisimpleRepresentation ((stdRep ℂ 2).comp logNormUnipotent) := by
  intro h
  set ρ := (stdRep ℂ 2).comp logNormUnipotent
  have hact (w : WeilGroupReal) (v : Fin 2 → ℂ) :
      ρ w v = ![v 0 + (Real.log (norm w : ℝ) : ℂ) * v 1, v 1] := by
    ext i
    fin_cases i <;> simp [ρ, stdRep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  -- the stable line `ℂ e₀`
  have hline (v : Fin 2 → ℂ) : v ∈ ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) ↔ v 1 = 0 := by
    rw [Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ by simp [← hc], fun hv ↦ ⟨v 0, ?_⟩⟩
    ext i
    fin_cases i <;> simp [hv]
  have he₀ (w : WeilGroupReal) : ∃ t : ℂ, ρ w (Pi.single 0 1) = t • Pi.single 0 1 :=
    ⟨1, by ext i; fin_cases i <;> simp [hact]⟩
  obtain ⟨τ, hτ⟩ := exists_isCompl (Subrepresentation.spanSingleton _ he₀)
  have hc : IsCompl (ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ)) τ.toSubmodule := by
    rw [← Subrepresentation.toSubmodule_spanSingleton _ he₀]
    exact Subrepresentation.isCompl_toSubmodule.mpr hτ
  have hdisj (x : Fin 2 → ℂ) (hxσ : x 1 = 0) (hxτ : x ∈ τ.toSubmodule) : x = 0 :=
    Submodule.disjoint_def.mp hc.disjoint x ((hline x).mpr hxσ) hxτ
  -- `e₁` decomposes as `a + b` with `a ∈ ℂ e₀` and `b ∈ τ`, so `b 1 = 1`
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := (Pi.single 1 1 : Fin 2 → ℂ)))
  have hb₁ : b 1 = 1 := by
    have := congrFun hab 1
    rw [Pi.add_apply, (hline a).mp ha] at this
    simpa using this
  -- an element with `log |norm w| = 1` moves `b` by `e₀`, which lies in `ℂ e₀ ∩ τ = 0`
  obtain ⟨w, hw⟩ := norm_surjective (Units.mk0 (Real.exp 1) (Real.exp_pos 1).ne')
  have hmem : ρ w b - b ∈ τ.toSubmodule := sub_mem (τ.apply_mem_toSubmodule w hb) hb
  have hzero := hdisj _ (by simp [hact]) hmem
  have := congrFun hzero 0
  simp [hact, hw, hb₁] at this

end WeilGroupReal

end TauCeti.ClassFieldTheory
