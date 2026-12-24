/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior derivative as a differential operator between form bundles

Real differential $`k`-forms on a smooth manifold $`M` are the smooth sections of the bundle
$`\Lambda^k(T)\cdot M` with fibres
$`T_x M \,[\bigwedge^{\mathrm{Fin}\,k}]\!\to_L[\mathbb{R}]\; \mathbb{R}`. The exterior derivative
$`d : \Gamma(\Lambda^k(T)\cdot M) \to \Gamma(\Lambda^{k+1}(T)\cdot M)`
({forward}`TauCeti.mextDerivSection`) is the manifold exterior derivative {name}`TauCeti.mextDerivₗ`
of smooth forms, read on these sections. This file places it in the theory of differential operators
between sections of vector bundles, in Grothendieck's sense of iterated commutators with
multiplication by smooth functions ({name}`TauCeti.differentialOperators`), and computes its
principal symbol.

By the Leibniz rule $`d(f \omega) = df \land \omega + f\, d\omega`
({forward}`TauCeti.mextDerivSection_smul_apply`), the commutator $`[d, f]` is exterior
multiplication by $`df`, which is linear over the smooth functions, so $`d` is a differential
operator of order at most one ({forward}`TauCeti.mextDerivSection_mem_differentialOperators_one`);
in particular it does not enlarge supports. Its principal symbol at a covector
$`\xi \in T_x\cdot M`, in the geometric convention, is exterior multiplication by $`\xi`:

$`\sigma_{\mathrm{geom}}(d)(\xi)\, \omega = \xi \land \omega`

({forward}`TauCeti.sectionPrincipalSymbol_mextDerivSection_apply`), the wedge product
{name}`ContinuousAlternatingMap.pairedWedge` of the $`1`-form $`\xi` with $`\omega`, whose degree
$`1 + k` is identified with $`k + 1`. In the Fourier convention, where $`\partial_j` has symbol
$`i \xi_j`, the symbol is $`i \xi \land \cdot`. Since $`d \circ d = 0`
({forward}`TauCeti.mextDerivSection_comp_mextDerivSection`) and principal symbols multiply under
composition, the symbols form a complex, $`\sigma(d)(\xi) \circ \sigma(d)(\xi) = 0`
({forward}`TauCeti.sectionPrincipalSymbol_mextDerivSection_comp_sectionPrincipalSymbol_mextDerivSection`):
the symbol sequence of the de Rham complex.

This sequence is exact at every nonzero covector $`\xi`
({forward}`TauCeti.exact_sectionPrincipalSymbol_mextDerivSection`), so the de Rham complex is an
elliptic complex: if $`\xi \land \beta = 0` and $`\xi(r) = 1`, the homotopy formula
$`\iota_r (\xi \land \beta) + \xi \land \iota_r \beta = \xi(r) \beta` gives
$`\beta = \xi \land \iota_r \beta`. In degree $`0` the symbol $`c \mapsto c \xi` is injective
({forward}`TauCeti.injective_sectionPrincipalSymbol_mextDerivSection_zero`), but its image is the
line through $`\xi`, so $`d` on functions is elliptic exactly in dimension at most one
({forward}`TauCeti.isSectionEllipticAt_mextDerivSection_zero_iff`). In degrees $`1 \le k \le \dim M`
the symbol $`\xi \land \cdot` kills a nonzero $`k`-form, and above the dimension both form bundles
are zero, so $`d` on $`k`-forms is elliptic exactly when $`\dim M < k`, or $`k = 0` and
$`\dim M \le 1` ({forward}`TauCeti.isSectionEllipticAt_mextDerivSection_iff`). Once $`\dim M \ge 2`,
a single exterior derivative is elliptic in no degree $`k \le \dim M`; only the complex is.

## Main results

* {forward}`TauCeti.mextDerivSection`: the exterior derivative on smooth sections of the form
  bundles.
* {forward}`TauCeti.mextDerivSection_smul_apply`: the Leibniz rule
  $`d(f \omega) = df \land \omega + f\, d\omega`.
* {forward}`TauCeti.mextDerivSection_mem_differentialOperators_one`: $`d` is a differential operator
  of order at most one.
* {forward}`TauCeti.tsupport_mextDerivSection_apply_subset`: $`d` does not enlarge supports.
* {forward}`TauCeti.sectionPrincipalSymbol_mextDerivSection_apply`: the principal symbol of $`d` at
  $`\xi` is $`\xi \land \cdot`.
* {forward}`TauCeti.mextDerivSection_comp_mextDerivSection`,
  {forward}`TauCeti.mextDerivSection_mextDerivSection`: $`d \circ d = 0`, also in the applied form
  $`d(d(s)) = 0`.
* {forward}`TauCeti.mextDerivSection_eq_zero_of_finrank_le`: $`d` vanishes on forms of degree at
  least the dimension, so top-degree forms are closed.
* {forward}`TauCeti.sectionPrincipalSymbol_mextDerivSection_comp_sectionPrincipalSymbol_mextDerivSection`:
  the principal symbols of $`d` form a complex.
* {forward}`TauCeti.exact_sectionPrincipalSymbol_mextDerivSection`: this symbol complex is exact at
  every nonzero covector.
* {forward}`TauCeti.injective_sectionPrincipalSymbol_mextDerivSection_zero`: the symbol of $`d` on
  functions is injective at every nonzero covector.
* {forward}`TauCeti.isSectionEllipticAt_mextDerivSection_zero_iff`: $`d` on functions is elliptic
  exactly in dimension at most one.
* {forward}`TauCeti.isSectionEllipticAt_mextDerivSection_iff`: $`d` on $`k`-forms is elliptic
  exactly above the dimension, or on functions in dimension at most one.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Springer GTM 94,
  Chapter 6 (differential operators, their symbols and the de Rham complex).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

variable (I M) in
/-- *The exterior derivative* $`d : \Gamma(\Lambda^k(T)\cdot M) \to \Gamma(\Lambda^{k+1}(T)\cdot M)`
on the smooth sections of the bundles of real differential forms, whose fibre at $`x` is
$`T_x M \,[\bigwedge^{\mathrm{Fin}\,k}]\!\to_L[\mathbb{R}]\; \mathbb{R}`:
the manifold exterior derivative {name}`TauCeti.mextDerivₗ` of the
corresponding smooth forms. -/
def mextDerivSection (k : ℕ) :
    Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ where
  toFun s := (mextDerivₗ I k (SmoothBundleForm.ofContMDiffSection s)).toContMDiffSection
  map_add' s t := by
    ext x : 1
    simp
  map_smul' c s := by
    ext x : 1
    simp

/-- The value of $`d(s)` at {lean}`x` is the manifold exterior derivative of {lean}`s` at {lean}`x`.
-/
@[simp]
theorem mextDerivSection_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    mextDerivSection I M k s x = mextDeriv (⇑s) x := by
  simp [mextDerivSection, mextDerivₗ_apply]

/-- The section $`d(s)` is the exterior derivative of the smooth form {lean}`s`. -/
@[simp]
theorem ofContMDiffSection_mextDerivSection
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (mextDerivSection I M k s) =
      mextDerivₗ I k (SmoothBundleForm.ofContMDiffSection s) :=
  Subtype.ext (funext fun x ↦ by
    rw [SmoothBundleForm.coe_ofContMDiffSection, mextDerivSection_apply, mextDerivₗ_apply,
      SmoothBundleForm.coe_ofContMDiffSection])

/-- $`d \circ d = 0` on the smooth sections of the form bundles. -/
@[simp]
theorem mextDerivSection_comp_mextDerivSection :
    mextDerivSection I M (k + 1) ∘ₗ mextDerivSection I M k = 0 := by
  ext s x : 2
  have hds : ⇑(mextDerivSection I M k s) = mextDeriv ⇑s := funext (mextDerivSection_apply s)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
    mextDerivSection_apply, hds]
  simpa using congrFun (SmoothForm.mextDeriv_mextDeriv (SmoothBundleForm.ofContMDiffSection s)) x

/-- $`d(d(s)) = 0` for every smooth section {lean}`s` of the form bundle. -/
@[simp]
theorem mextDerivSection_mextDerivSection
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) :
    mextDerivSection I M (k + 1) (mextDerivSection I M k s) = 0 :=
  LinearMap.congr_fun mextDerivSection_comp_mextDerivSection s

/-- *The exterior derivative vanishes in degrees at least the dimension*: on a manifold of finite
dimension at most {lean}`k`, the exterior derivative of smooth {lean}`k`-forms, read on sections of
$`\Lambda^k(T)\cdot M`, is zero. -/
theorem mextDerivSection_eq_zero_of_finrank_le [FiniteDimensional ℝ E] (h : finrank ℝ E ≤ k) :
    mextDerivSection I M k = 0 := by
  ext s x : 2
  rw [mextDerivSection_apply, mextDeriv_eq_zero_of_finrank_le h, LinearMap.zero_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply]

/-- *The Leibniz rule* $`d(f \omega) = df \land \omega + f\, d\omega` for a smooth function
{lean}`f` and a smooth section $`\omega` of $`\Lambda^k(T)\cdot M`, evaluated on tangent vectors:
$`df \land \omega` is the wedge of the $`1`-form $`(df)_x` with $`\omega(x)`, whose degree $`1 + k`
is identified with $`k + 1`. -/
theorem mextDerivSection_smul_apply (f : C^∞⟮I, M; ℝ⟯)
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    mextDerivSection I M k (f • s) x v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (mvfderiv I f x)) (s x) (v ∘ Fin.cast (Nat.add_comm 1 k)) +
        f x * mextDerivSection I M k s x v := by
  have h := SmoothForm.mextDerivₗ_funSMulₗ_apply f (SmoothBundleForm.ofContMDiffSection s) x v
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', mextDeriv_ofFunction] at h
  simpa [mextDerivₗ_apply, ContMDiffSection.coe_smul_contMDiffMap, Pi.smul_def'] using h

variable (I M k) in
/-- *The exterior derivative is a differential operator of order at most one*: by the Leibniz
rule, its commutator with multiplication by a smooth function $`f` is exterior multiplication by
$`df`, which is linear over the smooth functions. -/
theorem mextDerivSection_mem_differentialOperators_one :
    mextDerivSection I M k ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b s ↦ ContMDiffSection.ext fun x ↦ ?_
  ext v
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, _root_.sub_apply,
    _root_.smul_apply, mextDerivSection_smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.pairedWedge_smul_right]
  ring

/-- The exterior derivative does not enlarge supports. -/
theorem tsupport_mextDerivSection_apply_subset [FiniteDimensional ℝ E] [T2Space M]
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) :
    (mextDerivSection I M k s).tsupport ⊆ s.tsupport :=
  tsupport_differentialOperators_section_apply_subset
    (mextDerivSection_mem_differentialOperators_one I M k) s

section PrincipalSymbol

variable [FiniteDimensional ℝ E] [T2Space M] {x : M}

/-- *The principal symbol of the exterior derivative* at a covector $`\xi \in T_x\cdot M` is
exterior multiplication by {lean}`ξ`, $`\sigma_{\mathrm{geom}}(d)(\xi)\, \alpha = \xi \land \alpha`:
the wedge of the $`1`-form {lean}`ξ` with {lean}`α`, whose degree $`1 + k` is identified with
$`k + 1`. -/
@[simp]
theorem sectionPrincipalSymbol_mextDerivSection_apply (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)
    (v : Fin (k + 1) → TangentSpace I x) :
    sectionPrincipalSymbol I hx
        ⟨mextDerivSection I M k, mextDerivSection_mem_differentialOperators_one I M k⟩ ξ α v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ) α
          (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M ℝ y) ∞ x α
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one]
  simp only [_root_.sub_apply, _root_.smul_apply,
    mextDerivSection_smul_apply, smul_eq_mul, add_sub_cancel_right]

/-- *The symbols of the de Rham complex form a complex*: since $`d \circ d = 0` and principal
symbols multiply under composition, $`\sigma(d)(\xi) \circ \sigma(d)(\xi) = 0`, that is
$`\xi \land \xi \land \alpha = 0`. -/
@[simp]
theorem sectionPrincipalSymbol_mextDerivSection_comp_sectionPrincipalSymbol_mextDerivSection
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx
        ⟨mextDerivSection I M (k + 1), mextDerivSection_mem_differentialOperators_one I M (k + 1)⟩
          ξ ∘ₗ
      sectionPrincipalSymbol I hx
        ⟨mextDerivSection I M k, mextDerivSection_mem_differentialOperators_one I M k⟩ ξ = 0 := by
  rw [← sectionPrincipalSymbol_comp]
  simp only [mextDerivSection_comp_mextDerivSection]
  -- The operator `⟨0, _⟩` is the zero element of the submodule of operators of order two.
  exact sectionPrincipalSymbol_zero hx ξ

/-- The principal symbol $`\sigma(d)(\xi) \alpha = \xi \land \alpha` of the exterior derivative
vanishes exactly when the wedge $`\xi \land \alpha`, of degree $`1 + k`, vanishes. -/
theorem sectionPrincipalSymbol_mextDerivSection_eq_zero_iff (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) :
    sectionPrincipalSymbol I hx
        ⟨mextDerivSection I M k, mextDerivSection_mem_differentialOperators_one I M k⟩ ξ α = 0 ↔
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ) α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext u
  · simpa [Function.comp_def] using congrArg (fun φ ↦ φ (u ∘ Fin.cast (Nat.add_comm 1 k).symm)) h
  · simp [h]

/-- *The symbol sequence of the de Rham complex is exact.* At a nonzero covector
$`\xi \in T_x\cdot M`, the principal symbols $`\sigma(d)(\xi) = \xi \land \cdot` of the exterior
derivatives
$`\Gamma(\Lambda^k(T)\cdot M) \to \Gamma(\Lambda^{k+1}(T)\cdot M) \to \Gamma(\Lambda^{k+2}(T)\cdot M)`
form an exact sequence: a $`(k + 1)`-covector $`\beta` with $`\xi \land \beta = 0` is
$`\xi \land \alpha` for a {lean}`k`-covector $`\alpha`. So the de Rham complex is an elliptic
complex. -/
theorem exact_sectionPrincipalSymbol_mextDerivSection (hx : I.IsInteriorPoint x)
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact
      (sectionPrincipalSymbol I hx
        ⟨mextDerivSection I M k, mextDerivSection_mem_differentialOperators_one I M k⟩ ξ)
      (sectionPrincipalSymbol I hx
        ⟨mextDerivSection I M (k + 1), mextDerivSection_mem_differentialOperators_one I M (k + 1)⟩
          ξ) := by
  refine fun β ↦ ⟨fun hβ ↦ ?_, ?_⟩
  · -- `ξ ∧ β = 0`, so `β = ξ ∧ ι_r β` for a vector `r` with `ξ r = 1`.
    have hw := (sectionPrincipalSymbol_mextDerivSection_eq_zero_iff hx ξ β).1 hβ
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hξ
    have hr : ξ ((ξ v)⁻¹ • v) = 1 := by simpa using inv_mul_cancel₀ hv
    refine ⟨ContinuousAlternatingMap.curryLeftTopological β ((ξ v)⁻¹ • v), ?_⟩
    ext w
    rw [sectionPrincipalSymbol_mextDerivSection_apply,
      ContinuousAlternatingMap.pairedWedge_curryLeftTopological_of_pairedWedge_eq_zero hw
        (by simpa using hr)]
    simp [Function.comp_def]
  · rintro ⟨α, rfl⟩
    exact LinearMap.congr_fun
      (sectionPrincipalSymbol_mextDerivSection_comp_sectionPrincipalSymbol_mextDerivSection hx ξ) α

/-- *The symbol of $`d` on functions is injective.* At a nonzero covector $`\xi \in T_x\cdot M`, the
principal symbol $`\sigma(d)(\xi) c = c \xi` of
$`d : \Gamma(\Lambda^0(T)\cdot M) \to \Gamma(\Lambda^1(T)\cdot M)` is injective. -/
theorem injective_sectionPrincipalSymbol_mextDerivSection_zero (hx : I.IsInteriorPoint x)
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionPrincipalSymbol I hx
      ⟨mextDerivSection I M 0, mextDerivSection_mem_differentialOperators_one I M 0⟩ ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have ha : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ ≠ 0 :=
    mt (ContinuousAlternatingMap.ofSubsingleton_eq_zero_iff _).1 hξ
  exact (ContinuousAlternatingMap.pairedWedge_zeroForm_eq_zero_iff_of_ne_zero ha).1
    ((sectionPrincipalSymbol_mextDerivSection_eq_zero_iff hx ξ c).1 hc)

/-- *$`d` on functions is elliptic exactly in dimension at most one.* At an interior point,
$`d : \Gamma(\Lambda^0(T)\cdot M) \to \Gamma(\Lambda^1(T)\cdot M)` is elliptic exactly when
$`\dim M \le 1`: its symbol $`c \mapsto c \xi` at a nonzero covector $`\xi` has the line through
$`\xi` as image, which is all of $`T_x\cdot M` only in dimension one. For instance on
$`\mathbb{R}^2` the symbol at $`\xi = dx` misses $`dy`. -/
theorem isSectionEllipticAt_mextDerivSection_zero_iff (hx : I.IsInteriorPoint x) :
    IsSectionEllipticAt
        ⟨mextDerivSection I M 0, mextDerivSection_mem_differentialOperators_one I M 0⟩ x ↔
      finrank ℝ E ≤ 1 := by
  -- `0`-covectors form a line and `1`-covectors form the dual of `E`.
  have hrank : finrank ℝ (E [⋀^Fin 0]→L[ℝ] ℝ) = 1 ∧
      finrank ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) = finrank ℝ E :=
    ⟨by rw [← (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E (F := ℝ)
        (ι := Fin 0)).toLinearEquiv.finrank_eq, Module.finrank_self],
      by rw [← (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).toLinearEquiv.finrank_eq, ContinuousLinearMap.dual_finrank_eq]⟩
  refine ⟨fun h ↦ ?_, fun hE ↦ isSectionEllipticAt_iff.2 fun hx' ξ hξ ↦
    sectionPrincipalSymbol_bijective_of_injective ?_ hx'
      (injective_sectionPrincipalSymbol_mextDerivSection_zero hx' hξ)⟩
  · -- In positive dimension, ellipticity forces the two ranks `1` and `dim E` to agree.
    by_contra! hE
    have := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hE)
    have h01 := h.finrank_eq hx
    rw [hrank.1, hrank.2] at h01
    omega
  · -- In dimension one, `0`-covectors and `1`-covectors both form lines.
    -- The covector `ξ ≠ 0` lives on `TangentSpace I x`, which is by definition `E`.
    have hpos : 0 < finrank ℝ (E →L[ℝ] ℝ) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨ξ, hξ⟩
    rw [ContinuousLinearMap.dual_finrank_eq] at hpos
    rw [hrank.1, hrank.2]
    omega

/-- *$`d` is not elliptic in degrees from $`1` to the dimension.* At an interior point,
$`d : \Gamma(\Lambda^k(T)\cdot M) \to \Gamma(\Lambda^{k+1}(T)\cdot M)` is elliptic exactly when
$`\dim M < k`, where both form bundles are zero, or $`k = 0` and $`\dim M \le 1`. For
$`1 \le k \le \dim M` and a nonzero covector $`\xi`, the symbol $`\xi \land \cdot` kills a nonzero
{lean}`k`-form; on a curve, for instance, $`d` on $`1`-forms has the zero bundle as target. -/
theorem isSectionEllipticAt_mextDerivSection_iff (hx : I.IsInteriorPoint x) :
    IsSectionEllipticAt
        ⟨mextDerivSection I M k, mextDerivSection_mem_differentialOperators_one I M k⟩ x ↔
      finrank ℝ E < k ∨ k = 0 ∧ finrank ℝ E ≤ 1 := by
  rcases k with _ | k
  · rw [isSectionEllipticAt_mextDerivSection_zero_iff hx]
    omega
  refine ⟨fun h ↦ .inl ?_, fun hE ↦ isSectionEllipticAt_iff.2 fun _ ξ _ ↦ ?_⟩
  · -- For `k + 1 ≤ dim E`, the symbol at a nonzero covector `ξ` kills a nonzero `(k + 1)`-form.
    -- The covector `ξ` lives on `TangentSpace I x`, which is by definition `E`.
    by_contra! hE
    have : Nontrivial (TangentSpace I x →L[ℝ] ℝ) := Module.nontrivial_of_finrank_pos (R := ℝ) <| by
      rw [ContinuousLinearMap.dual_finrank_eq]
      change 0 < finrank ℝ E
      omega
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
    have ha : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ ≠ 0 :=
      mt (ContinuousAlternatingMap.ofSubsingleton_eq_zero_iff _).1 hξ
    have hk : k < finrank ℝ (TangentSpace I x) := by
      change k < finrank ℝ E
      omega
    obtain ⟨ψ, hψ, hw⟩ := ContinuousAlternatingMap.exists_ne_zero_pairedWedge_eq_zero ha hk
    refine hψ ((isSectionEllipticAt_iff.1 h hx ξ hξ).injective ?_)
    rw [map_zero, sectionPrincipalSymbol_mextDerivSection_eq_zero_iff hx]
    exact hw
  · -- Above the dimension both form bundles are zero; `TangentSpace I x` is by definition `E`.
    have hk : finrank ℝ (TangentSpace I x) < k + 1 := by
      change finrank ℝ E < k + 1
      omega
    refine ⟨fun α β _ ↦ ?_, fun β ↦ ⟨0, ?_⟩⟩
    · rw [ContinuousAlternatingMap.eq_zero_of_finrank_lt (K := ℝ) α (by simpa using hk),
        ContinuousAlternatingMap.eq_zero_of_finrank_lt (K := ℝ) β (by simpa using hk)]
    · rw [map_zero, ContinuousAlternatingMap.eq_zero_of_finrank_lt (K := ℝ) β
        (by simpa using hk.trans (Nat.lt_add_one _))]

end PrincipalSymbol

end TauCeti
