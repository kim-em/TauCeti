/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic
public import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.LineDeriv
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Differential operators on $`C^{\infty}(E)` and wave front sets

Let $`E` be a finite-dimensional real inner product space and $`D` a differential operator of order
at most $`m` on the smooth functions on $`E`, in Grothendieck's sense of iterated commutators with
multiplication operators ({name}`TauCeti.differentialOperators`). For a distribution $`S` on an open
set $`\Omega \subseteq E`, the functional $`\varphi \mapsto S(D(\varphi))` on test functions on
$`\Omega` is again a distribution, and it is microlocally smooth wherever $`S` is
({forward}`Distribution.exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators`).
It costs at most $`m` orders of Sobolev regularity: it is microlocally $`H^{s - m}` wherever $`S` is
microlocally $`H^s`, so that
$`\operatorname{WF}_{s - m}(S \circ D) \subseteq \operatorname{WF}_s(S)`, and $`H^{s - m}` near
every point near which $`S` is $`H^s`
({forward}`Distribution.exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators`).
In coordinates $`D = \sum_{|\alpha| \le m} c_{\alpha} \partial^{\alpha}`
({name}`Module.Basis.eq_coordinateOperator_coordinateCoeff`), so $`\varphi \mapsto S(D(\varphi))` is
built from $`S` by multiplications by the smooth coefficients $`c_{\alpha}`, which enlarge neither
wave front sets nor $`H^s` wave front sets, and differentiations, which do not enlarge wave front
sets and cost one order of Sobolev regularity each.

Conversely, $`S` is as regular as $`\varphi \mapsto S(D(\varphi))` at the covectors where $`D` is
elliptic. If the principal symbol $`\sigma(D)(x, \langle \xi, \cdot \rangle)`
({name}`TauCeti.smoothPrincipalSymbol`, defined by iterated commutators) does not vanish and
$`\varphi \mapsto S(D(\varphi))` is microlocally smooth at $`(x, \xi)`, then so is $`S`
({forward}`Distribution.IsMicrolocallySmoothAt.of_mem_differentialOperators`), and
$`\operatorname{WF}(S) \subseteq \operatorname{WF}(\varphi \mapsto S(D(\varphi))) \cup \operatorname{Char}(D)`
({forward}`Distribution.waveFrontSet_subset_waveFrontSet_union_of_mem_differentialOperators`). The
functional $`\varphi \mapsto S(D(\varphi))` is $`D^t S` for the formal transpose $`D^t` of $`D`,
which is again a differential operator of order at most $`m`
({name}`LinearMap.exists_isFormalTranspose_of_mem_differentialOperators`) with principal symbol
$`(-1)^m \sigma(D)` ({name}`LinearMap.IsFormalTranspose.smoothPrincipalSymbol_eq`). Writing
$`D^t = \sum_{|\alpha| \le m} d_{\alpha} \partial^{\alpha}` in coordinates, the formal transpose of
this expression is
$`\varphi \mapsto \sum_{|\alpha| \le m} (-1)^{|\alpha|} \partial^{\alpha}(d_{\alpha} \varphi)`
({name}`LinearMap.isFormalTranspose_coordinateOperator`), which is $`D` by uniqueness of formal
transposes. So $`\varphi \mapsto S(D(\varphi))` is the distribution
$`\sum_{|\alpha| \le m} d_{\alpha} \partial^{\alpha} S`, with principal symbol $`(-1)^m \sigma(D)`
({forward}`Distribution.exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators`),
to which microlocal elliptic regularity for operators with smooth coefficients applies
({name}`Distribution.IsMicrolocallySmoothAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`).

The same holds for square systems: if $`R(j)` is the transpose
$`\varphi \mapsto \sum_{i} S(i)(D(i, j)(\varphi))` of distributions $`S(i)` by differential
operators $`D(i, j)`, the matrix of principal symbols
$`\sigma(D(i, j))(x, \langle \xi, \cdot \rangle)` is invertible and every $`R(j)` is microlocally
smooth at $`(x, \xi)`, then so is every $`S(i)`
({forward}`Distribution.IsMicrolocallySmoothAt.of_forall_mem_differentialOperators`). In local
frames, a differential operator between vector bundles is such a system.

## Main results

* {forward}`Distribution.exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators`:
  a differential operator on $`C^{\infty}(E)` acts on distributions by transposition without
  enlarging their wave front sets.
* {forward}`Distribution.exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators`:
  a differential operator of order at most $`m` on $`C^{\infty}(E)` acts on distributions by
  transposition, costing at most $`m` orders of microlocal and of local Sobolev regularity.
* {forward}`Distribution.eq_of_forall_apply_eq_of_mem_differentialOperators`: this transpose is
  unique.
* {forward}`Distribution.exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators`:
  this action in coordinates, as an operator $`\sum_{i} g(i) \partial^{v(i)}` with smooth
  coefficients whose principal symbol is $`(-1)^m \sigma(D)`.
* {forward}`Distribution.IsMicrolocallySmoothAt.of_mem_differentialOperators`,
  {forward}`Distribution.waveFrontSet_subset_waveFrontSet_union_of_mem_differentialOperators`:
  microlocal elliptic regularity for this action.
* {forward}`Distribution.IsMicrolocallySmoothAt.of_forall_mem_differentialOperators`,
  {forward}`Distribution.waveFrontSet_subset_iUnion_waveFrontSet_union_of_forall_mem_differentialOperators`:
  microlocal elliptic regularity for square systems of such transposes.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §8.1 (differential operators with smooth coefficients do not enlarge wave front
  sets) and Theorem 8.3.1 (microlocal elliptic regularity).
* L. Hörmander, _Lectures on Nonlinear Hyperbolic Differential Equations_, Springer, 1997,
  §11.1 (the $`H^s` wave front set and its behaviour under differential operators).
-/

public section

noncomputable section

open Set Function TopologicalSpace LineDeriv
open scoped ContDiff Manifold Distributions Topology RealInnerProductSpace

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

section Transpose

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The operator {lean}`D` on $`C^{\infty}(E)` does not enlarge supports and acts on the
distributions on {lean}`Ω` by transposition: every $`S` has a transpose $`R` with
$`R(\varphi) = S(D(\varphi))` for every test function $`\varphi`, microlocally smooth wherever $`S`
is and microlocally $`H^{s - k}` wherever $`S` is microlocally $`H^s`. -/
private def HasMicrolocalTranspose (Ω : Opens E)
    (D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (k : ℕ) : Prop :=
  (∀ f, tsupport (D f) ⊆ tsupport f) ∧
    ∀ S : 𝓓'(Ω, ℂ), ∃ R : 𝓓'(Ω, ℂ),
      (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → R φ = S ψ) ∧
        (∀ x ξ, S.IsMicrolocallySmoothAt x ξ → R.IsMicrolocallySmoothAt x ξ) ∧
        ∀ s x ξ, S.IsMicrolocallySobolevAt s x ξ → R.IsMicrolocallySobolevAt (s - k) x ξ

namespace HasMicrolocalTranspose

private theorem mono {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {k k' : ℕ}
    (h : HasMicrolocalTranspose Ω D k) (hk : k ≤ k') : HasMicrolocalTranspose Ω D k' := by
  refine ⟨h.1, fun S ↦ ?_⟩
  obtain ⟨R, hR, hR', hR''⟩ := h.2 S
  exact ⟨R, hR, hR', fun s x ξ hS ↦ (hR'' s x ξ hS).mono (by gcongr)⟩

private theorem id : HasMicrolocalTranspose Ω LinearMap.id 0 :=
  ⟨fun _ ↦ subset_rfl, fun S ↦ ⟨S, fun φ ψ f hf hψ ↦ by
    rw [show ψ = φ from TestFunction.ext fun x ↦ by simp [hψ, ← hf]], fun _ _ h ↦ h,
    fun _ _ _ h ↦ by simpa using h⟩⟩

private theorem zero (k : ℕ) : HasMicrolocalTranspose Ω 0 k :=
  ⟨fun _ ↦ by simp, fun S ↦ ⟨(0 : ℂ) • S, fun φ ψ f _ hψ ↦ by
    rw [show ψ = 0 from TestFunction.ext fun x ↦ by simp [hψ]]; simp,
    fun _ _ hS ↦ hS.smul 0, fun _ _ _ hS ↦ (hS.smul 0).mono (sub_le_self _ k.cast_nonneg)⟩⟩

private theorem comp {D₁ D₂ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {k₁ k₂ : ℕ}
    (h₁ : HasMicrolocalTranspose Ω D₁ k₁) (h₂ : HasMicrolocalTranspose Ω D₂ k₂) :
    HasMicrolocalTranspose Ω (D₁ ∘ₗ D₂) (k₁ + k₂) := by
  refine ⟨fun f ↦ (h₁.1 _).trans (h₂.1 f), fun S ↦ ?_⟩
  obtain ⟨R₁, hR₁, hR₁', hR₁''⟩ := h₁.2 S
  obtain ⟨R, hR, hR', hR''⟩ := h₂.2 R₁
  refine ⟨R, fun φ ψ f hf hψ ↦ ?_, fun x ξ hS ↦ hR' x ξ (hR₁' x ξ hS),
    fun s x ξ hS ↦ by simpa [sub_sub] using hR'' _ x ξ (hR₁'' s x ξ hS)⟩
  -- The intermediate test function `D₂ φ`.
  obtain ⟨χ, hχ⟩ := TestFunction.exists_coe_eq_of_tsupport_subset
    (contMDiff_iff_contDiff.1 (D₂ f).contMDiff).contDiffOn (hf ▸ h₂.1 f)
  rw [hR φ χ f hf hχ, hR₁ χ ψ (D₂ f) hχ.symm hψ]

private theorem add {D₁ D₂ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {k : ℕ}
    (h₁ : HasMicrolocalTranspose Ω D₁ k) (h₂ : HasMicrolocalTranspose Ω D₂ k) :
    HasMicrolocalTranspose Ω (D₁ + D₂) k := by
  refine ⟨fun f ↦ (tsupport_add _ _).trans (union_subset (h₁.1 f) (h₂.1 f)), fun S ↦ ?_⟩
  obtain ⟨R₁, hR₁, hR₁', hR₁''⟩ := h₁.2 S
  obtain ⟨R₂, hR₂, hR₂', hR₂''⟩ := h₂.2 S
  refine ⟨R₁ + R₂, fun φ ψ f hf hψ ↦ ?_, fun x ξ hS ↦ (hR₁' x ξ hS).add (hR₂' x ξ hS),
    fun s x ξ hS ↦ (hR₁'' s x ξ hS).add (hR₂'' s x ξ hS)⟩
  obtain ⟨ψ₁, hψ₁⟩ := TestFunction.exists_coe_eq_of_tsupport_subset
    (contMDiff_iff_contDiff.1 (D₁ f).contMDiff).contDiffOn (hf ▸ h₁.1 f)
  obtain ⟨ψ₂, hψ₂⟩ := TestFunction.exists_coe_eq_of_tsupport_subset
    (contMDiff_iff_contDiff.1 (D₂ f).contMDiff).contDiffOn (hf ▸ h₂.1 f)
  have hψ' : ψ = ψ₁ + ψ₂ := TestFunction.ext fun x ↦ by simp [hψ, hψ₁, hψ₂]
  simp [hR₁ φ ψ₁ f hf hψ₁, hR₂ φ ψ₂ f hf hψ₂, hψ']

private theorem sum {ι : Type*} (s : Finset ι)
    {D : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {k : ℕ}
    (h : ∀ i ∈ s, HasMicrolocalTranspose Ω (D i) k) :
    HasMicrolocalTranspose Ω (∑ i ∈ s, D i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem mulLeft (c : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    HasMicrolocalTranspose Ω (LinearMap.mulLeft ℝ c) 0 := by
  have hc : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.1 c.contMDiff
  refine ⟨fun f ↦ tsupport_mul_subset_right, fun S ↦
    ⟨smulLeftCLM Ω ℂ ⊤ c S, fun φ ψ f hf hψ ↦ ?_, fun _ _ hS ↦ hS.smulLeftCLM hc,
      fun _ _ _ hS ↦ by simpa using hS.smulLeftCLM hc⟩⟩
  rw [smulLeftCLM_apply_apply, show TestFunction.smulLeftCLM _ _ _ c φ = ψ from
    TestFunction.ext fun x ↦ by simp [hc, hψ, ← hf]]

private theorem lineDerivation (v : E) :
    HasMicrolocalTranspose Ω (TauCeti.lineDerivation ℝ v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] _) 1 := by
  refine ⟨fun f ↦ TauCeti.tsupport_lineDerivation_apply_subset v f, fun S ↦
    ⟨∂_{v} ((-1 : ℂ) • S), fun φ ψ f hf hψ ↦ ?_, fun _ _ hS ↦ (hS.smul (-1)).lineDerivOp v,
      fun _ _ _ hS ↦ by simpa using (hS.smul (-1)).lineDerivOp v⟩⟩
  rw [lineDerivOp_apply_apply, show ψ = ∂_{v} φ from TestFunction.ext fun x ↦ by
    rw [hψ, TestFunction.lineDerivOp_apply_eq_fderiv, ← hf]
    exact TauCeti.lineDerivation_apply_apply v f x]
  simp

private theorem multiIndexDeriv {ι : Type*} [Fintype ι] (v : ι → E) (α : ι → ℕ) :
    HasMicrolocalTranspose Ω (TauCeti.multiIndexDeriv (fun i ↦ TauCeti.lineDerivation ℝ (v i))
      (fun i j ↦ TauCeti.commute_lineDerivation (v i) (v j)) α) (∑ i, α i) := by
  classical
  induction α using TauCeti.multiIndex_induction_add_single with
  | zero => simpa [Module.End.one_eq_id] using id
  | add_single α i ih =>
    rw [TauCeti.multiIndexDeriv_add_single, Module.End.mul_eq_comp]
    convert ih.comp (lineDerivation (v i)) using 1
    simp [Finset.sum_add_distrib]

private theorem coordinateOperator {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) (m : ℕ)
    (c : (ι → ℕ) → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    HasMicrolocalTranspose Ω (TauCeti.coordinateOperator
      (fun i ↦ TauCeti.lineDerivation ℝ (v i))
      (fun i j ↦ TauCeti.commute_lineDerivation (v i) (v j)) m c) m := by
  rw [TauCeti.coordinateOperator_eq_sum_mulLeft]
  refine sum _ fun k hk ↦ sum _ fun α hα ↦ ((mulLeft (c α)).comp (multiIndexDeriv v α)).mono ?_
  rw [Finset.mem_piAntidiag] at hα
  rw [zero_add, hα.1]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)

end HasMicrolocalTranspose

/-- A differential operator {lean}`D` of order at most {lean}`m` on $`C^{\infty}(E)` acts on the
distributions on {lean}`Ω` by transposition, with the regularity bounds of
{name}`HasMicrolocalTranspose`. -/
private theorem hasMicrolocalTranspose_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m) :
    HasMicrolocalTranspose Ω D m := by
  classical
  have hD' := (Module.finBasis ℝ E).eq_coordinateOperator_coordinateCoeff hD
  exact hD' ▸ HasMicrolocalTranspose.coordinateOperator _ m _

/-- *Differential operators shift Sobolev regularity by their order.* Let {lean}`D` be a
differential operator of order at most {lean}`m` on the smooth functions on {lean}`E`, in
Grothendieck's sense of iterated commutators with multiplication operators. For every distribution
{lean}`S` on an open set {lean}`Ω`, the functional $`\varphi \mapsto S(D(\varphi))` on test
functions on {lean}`Ω` is a distribution $`R`, which is microlocally $`H^{s - m}` at every point and
direction at which {lean}`S` is microlocally $`H^s`, and $`H^{s - m}` near every point near which
{lean}`S` is $`H^s`.
-/
theorem exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    (S : 𝓓'(Ω, ℂ)) :
    ∃ R : 𝓓'(Ω, ℂ), (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f →
      R φ = S ψ) ∧
      (∀ s x ξ, S.IsMicrolocallySobolevAt s x ξ → R.IsMicrolocallySobolevAt (s - m) x ξ) ∧
      ∀ s x, S.IsLocallySobolevAt s x → R.IsLocallySobolevAt (s - m) x := by
  obtain ⟨R, hR, -, hR'⟩ := (hasMicrolocalTranspose_of_mem_differentialOperators hD).2 S
  refine ⟨R, hR, hR', fun s x hS ↦ ?_⟩
  -- Local `H^s` regularity is microlocal `H^s` regularity in every nonzero direction.
  exact (isLocallySobolevAt_iff_forall_isMicrolocallySobolevAt hS.mem).2 fun ξ _ ↦
    hR' s x ξ (hS.isMicrolocallySobolevAt ξ)

end Transpose

variable [FiniteDimensional ℝ E]

/-- *Differential operators act on distributions without enlarging wave front sets.* Let {lean}`D`
be a differential operator of order at most {lean}`m` on the smooth functions on {lean}`E`, in
Grothendieck's sense of iterated commutators with multiplication operators. For every distribution
{lean}`S` on an open set {lean}`Ω`, the functional $`\varphi \mapsto S(D(\varphi))` on test
functions on {lean}`Ω` is a distribution $`R`, and $`R` is microlocally smooth at every point and
direction at which {lean}`S` is. -/
theorem exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    (S : 𝓓'(Ω, ℂ)) :
    ∃ R : 𝓓'(Ω, ℂ), (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f →
      R φ = S ψ) ∧ ∀ x ξ, S.IsMicrolocallySmoothAt x ξ → R.IsMicrolocallySmoothAt x ξ := by
  -- Any Borel structure on `E` serves for the regularity bounds, which are not used here.
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨R, hR, hR', -⟩ := (hasMicrolocalTranspose_of_mem_differentialOperators hD).2 S
  exact ⟨R, hR, hR'⟩

/-- A differential operator {lean}`D` on $`C^{\infty}(E)` sends a smooth function {lean}`f` agreeing
with a test function {lean}`φ` on {lean}`Ω` to a function agreeing with a test function on
{lean}`Ω`, since {lean}`D` does not enlarge supports. -/
theorem _root_.TestFunction.exists_coe_eq_apply_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {φ : 𝓓(Ω, ℝ)} {f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯} (hf : ⇑f = φ) : ∃ ψ : 𝓓(Ω, ℝ), ⇑ψ = D f :=
  TestFunction.exists_coe_eq_of_tsupport_subset
    (contMDiff_iff_contDiff.1 (D f).contMDiff).contDiffOn
    (hf ▸ TauCeti.tsupport_differentialOperators_apply_subset hD f)

/-- *Uniqueness of transposes by differential operators.* For a differential operator {lean}`D` on
$`C^{\infty}(E)` and a distribution {lean}`T` on {lean}`Ω`, there is at most one distribution $`P`
on {lean}`Ω` with $`P(\varphi) = T(D(\varphi))` for every test function $`\varphi`. -/
theorem eq_of_forall_apply_eq_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {T P₁ P₂ : 𝓓'(Ω, ℂ)}
    (h₁ : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → P₁ φ = T ψ)
    (h₂ : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → P₂ φ = T ψ) :
    P₁ = P₂ := by
  ext φ
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_apply_of_mem_differentialOperators hD
    (f := ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩) rfl
  rw [h₁ φ ψ _ rfl hψ, h₂ φ ψ _ rfl hψ]

/-! ### Microlocal elliptic regularity -/

/-- The multi-indices $`\alpha : \operatorname{Fin}(n) \to \mathbb{N}` of order $`|\alpha| \le m`,
each tagged with its order. -/
private def multiIndicesLE (n m : ℕ) : Finset (Σ _ : ℕ, Fin n → ℕ) :=
  (Finset.range (m + 1)).sigma fun k ↦ Finset.piAntidiag Finset.univ k

omit [FiniteDimensional ℝ E] in
/-- The transpose of a distribution {lean}`S` by the operator
$`\varphi \mapsto \sum_{|\alpha| \le m} (-1)^{|\alpha|} \partial^{\alpha}(d_{\alpha} \varphi)`, for
smooth coefficients $`d_{\alpha}` and derivatives $`\partial^{\alpha}` along directions {lean}`b`,
is the distribution $`\sum_{|\alpha| \le m} d_{\alpha} \partial^{\alpha} S`: the derivatives of
{lean}`S` are taken along the reversed word of directions of each multi-index, which gives the same
distribution as the derivatives commute. -/
private theorem exists_apply_eq_sum_smulLeftCLM_iteratedLineDerivOp {n : ℕ} (b : Fin n → E)
    (m : ℕ) (d : (Fin n → ℕ) → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℝ))
    {f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯} (hf : ⇑f = φ) :
    ∃ ψ : 𝓓(Ω, ℝ), ⇑ψ = (∑ k ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (-1 : ℝ) ^ k • (TauCeti.multiIndexDeriv (fun i ↦ TauCeti.lineDerivation ℝ (b i))
          (fun i j ↦ TauCeti.commute_lineDerivation (b i) (b j)) α ∘ₗ
            LinearMap.mulLeft ℝ (d α))) f ∧
      S ψ = (∑ i ∈ multiIndicesLE n m,
        (1 : ℂ) • smulLeftCLM Ω ℂ ⊤ (d i.2)
          (∂^{b ∘ TauCeti.multiIndexWord i.2 ∘ Fin.rev} S)) φ := by
  refine ⟨∑ i ∈ multiIndicesLE n m, (-1 : ℝ) ^ (∑ j, i.2 j) • ∂^{b ∘ TauCeti.multiIndexWord i.2}
      (TestFunction.smulLeftCLM _ _ _ (d i.2) φ), ?_, ?_⟩
  · ext y
    simp only [multiIndicesLE, Finset.sum_sigma, _root_.sum_apply, LinearMap.coe_sum,
      Finset.sum_apply, ContMDiffMap.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    rw [← (Finset.mem_piAntidiag.1 hα).1]
    -- Both sides are `(-1) ^ |α|` times `D^{|α|} (d_α φ) (y)` evaluated on the word of `α`; the
    -- product `d_α φ` appears as `•` on one side and `*` on the other, and `smul_eq_mul` with
    -- `Pi.mul_def` brings both to the same pointwise product.
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      ContMDiffMap.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv,
      TauCeti.multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord,
      TestFunction.smulLeftCLM_apply (contMDiff_iff_contDiff.1 (d α).contMDiff),
      ContMDiffMap.coe_mul, hf, Pi.mul_def]
  · simp only [map_sum, map_smul, _root_.sum_apply, one_smul, smulLeftCLM_apply_apply,
      iteratedLineDerivOp_apply_apply, Function.comp_assoc, Fin.rev_involutive.comp_self,
      Function.comp_id]

omit [FiniteDimensional ℝ E] in
/-- The principal symbol of order {lean}`m` of
$`\sum_{|\alpha| \le m} d_{\alpha} \partial^{\alpha}`, with derivatives along the reversed words of
the multi-indices in the directions of a basis {lean}`b`, is
$`\xi \mapsto \sum_{|\alpha| = m} d_{\alpha}(x) \prod_i \langle \xi, b_i \rangle^{\alpha_i}`. -/
private theorem principalSymbol_multiIndexWord {n : ℕ} (b : Fin n → E) (m : ℕ)
    (d : (Fin n → ℕ) → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x ξ : E) :
    TauCeti.principalSymbol (multiIndicesLE n m) (fun i y ↦ 1 * (d i.2 y : ℂ))
        (fun i ↦ b ∘ TauCeti.multiIndexWord i.2 ∘ Fin.rev) m x ξ =
      ((∑ α ∈ Finset.piAntidiag Finset.univ m, d α x * ∏ i, ⟪ξ, b i⟫ ^ α i : ℝ) : ℂ) := by
  rw [TauCeti.principalSymbol_def, TauCeti.constCoeffPrincipalSymbol_def, multiIndicesLE,
    Finset.sum_filter, Finset.sum_sigma, Finset.sum_eq_single m]
  · push_cast
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp only [(Finset.mem_piAntidiag.1 hα).1, ↓reduceIte, one_mul]
    congr 1
    rw [Fintype.prod_equiv Fin.revPerm _ (fun l ↦ ((⟪ξ, b (TauCeti.multiIndexWord α l)⟫ : ℝ) : ℂ))
      fun l ↦ by simp [real_inner_comm]]
    exact TauCeti.prod_multiIndexWord α fun i ↦ ((⟪ξ, b i⟫ : ℝ) : ℂ)
  · intro k _ hk
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    simp [(Finset.mem_piAntidiag.1 hα).1, hk]
  · exact fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) h

/-- *A differential operator acting on distributions, in coordinates.* Let {lean}`D` be a
differential operator of order at most {lean}`m` on the smooth functions on {lean}`E`, in
Grothendieck's sense. There is an expression $`\sum_{i \in t} g(i) \partial^{v(i)}`, with smooth
real coefficients $`g(i)` and words of directions $`v(i)` of lengths $`k i \le m`, such that for
every distribution $`S` on an open set $`\Omega`, the transpose $`R : \varphi \mapsto S(D(\varphi))`
is the distribution $`\sum_{i \in t} g(i) \partial^{v(i)} S`, and the principal symbol of order
{lean}`m` of this expression is $`(-1)^m` times that of {lean}`D`. This turns statements about
operators $`\sum_{i \in t} c(i) g(i) \partial^{v(i)}` into statements about the transposes of
differential operators. -/
theorem exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m) :
    ∃ (ι : Type) (t : Finset ι) (k : ι → ℕ) (v : ∀ i, Fin (k i) → E) (g : ι → E → ℝ)
      (_ : ∀ i, ContDiff ℝ ∞ (g i)), (∀ i ∈ t, k i ≤ m) ∧
      (∀ x ξ : E, TauCeti.principalSymbol t (fun i y ↦ 1 * (g i y : ℂ)) v m x ξ =
        (((-1) ^ m * TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
          BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ) : ℝ) : ℂ)) ∧
      ∀ (Ω : Opens E) (S R : 𝓓'(Ω, ℂ)),
        (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → R φ = S ψ) →
        R = ∑ i ∈ t, (1 : ℂ) • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{v i} S) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  -- The formal transpose `D'` of `D` for a Haar measure, in coordinates `∑_{|α| ≤ m} d_α ∂^α`.
  obtain ⟨D', hD', hT⟩ := LinearMap.exists_isFormalTranspose_of_mem_differentialOperators hD
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  let b := Module.finBasis ℝ E
  let d := TauCeti.coordinateCoeff b.smoothCoord D'
  have hG := LinearMap.isFormalTranspose_coordinateOperator (μ := μ) b m d
  rw [← b.eq_coordinateOperator_coordinateCoeff hD'] at hG
  -- By uniqueness of formal transposes, `D φ = ∑_{|α| ≤ m} (-1) ^ |α| ∂^α (d_α φ)`.
  have hDG := (hT μ).symm.unique hG
  refine ⟨_, multiIndicesLE _ m, fun i ↦ ∑ j, i.2 j,
    fun i ↦ b ∘ TauCeti.multiIndexWord i.2 ∘ Fin.rev, fun i ↦ d i.2,
    fun i ↦ contMDiff_iff_contDiff.1 (d i.2).contMDiff, fun i hi ↦ ?_,
    fun x ξ ↦ ?_, fun Ω S R hR ↦ ?_⟩
  · have hi' : i.1 ≤ m ∧ ∑ j, i.2 j = i.1 := by simpa [multiIndicesLE, Nat.lt_succ_iff] using hi
    exact hi'.2.le.trans hi'.1
  · -- The principal symbol of `∑_{|α| ≤ m} d_α ∂^α` is `σ(D') = (-1) ^ m σ(D)`.
    have h₁ :=
      b.smoothPrincipalSymbol_eq_sum_coordinateCoeff ⟨D', hD'⟩ x (innerSL ℝ ξ : E →L[ℝ] ℝ)
    have h₂ := LinearMap.IsFormalTranspose.smoothPrincipalSymbol_eq (D := ⟨D, hD⟩)
      (D' := ⟨D', hD'⟩) (hT μ) (x := x) (innerSL ℝ ξ : E →L[ℝ] ℝ)
    rw [principalSymbol_multiIndexWord]
    exact congrArg _ (h₁.symm.trans h₂)
  · ext φ
    obtain ⟨ψ, hψ, hSψ⟩ := exists_apply_eq_sum_smulLeftCLM_iteratedLineDerivOp b m d S φ
      (f := ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩) rfl
    rw [hR φ ψ _ rfl (hDG ▸ hψ), hSψ]

/-- *Microlocal elliptic regularity for systems of differential operators on $`C^{\infty}(E)`*
(Hörmander I, Theorem 8.3.1). Let $`D(i, j)`, for $`i, j` in a finite type {lean}`ι`, be
differential operators of order at most {lean}`m` on the smooth functions on {lean}`E`, in
Grothendieck's sense, and let {lean}`ξ` be noncharacteristic for the system at {lean}`x`: the matrix
of the principal symbols $`\sigma(D(i, j))(x, \langle \xi, \cdot \rangle)` is invertible. If $`R(j)`
is the transpose $`\varphi \mapsto \sum_{i} S(i)(D(i, j)(\varphi))` of distributions {lean}`S i` on
{lean}`Ω`, and every $`R(j)` is microlocally smooth at $`(x, \xi)`, then so is every {lean}`S i`. -/
theorem IsMicrolocallySmoothAt.of_forall_mem_differentialOperators {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : ι → ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {x ξ : E} (hξ : (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
      BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ j, (R j).IsMicrolocallySmoothAt x ξ) (i : ι) : (S i).IsMicrolocallySmoothAt x ξ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  -- The formal transposes `D' i j` of the `D i j` for a Haar measure, in coordinates
  -- `∑_{|α| ≤ m} d_α ∂^α`.
  choose D' hD' hT using fun i j ↦ LinearMap.exists_isFormalTranspose_of_mem_differentialOperators
    (hD i j)
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  let b := Module.finBasis ℝ E
  let d (i j : ι) := TauCeti.coordinateCoeff b.smoothCoord (D' i j)
  -- By uniqueness of formal transposes, `D i j φ = ∑_{|α| ≤ m} (-1) ^ |α| ∂^α (d_α φ)`, so `R j`
  -- is the distribution `∑ i, ∑_{|α| ≤ m} d_α ∂^α (S i)`.
  have hDG (i j : ι) := by
    have hG := LinearMap.isFormalTranspose_coordinateOperator (μ := μ) b m (d i j)
    rw [← b.eq_coordinateOperator_coordinateCoeff (hD' i j)] at hG
    exact (hT i j μ).symm.unique hG
  have hRS (j : ι) : R j = ∑ i, ∑ α ∈ multiIndicesLE _ m, (1 : ℂ) •
      Distribution.smulLeftCLM Ω ℂ ⊤ (d i j α.2)
        (∂^{b ∘ TauCeti.multiIndexWord α.2 ∘ Fin.rev} (S i)) := by
    ext φ
    choose ψ hψ hSψ using fun i ↦ exists_apply_eq_sum_smulLeftCLM_iteratedLineDerivOp b m (d i j)
      (S i) φ (f := ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩) rfl
    rw [hR j φ ψ _ rfl fun i ↦ hDG i j ▸ hψ i, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hSψ i
  refine IsMicrolocallySmoothAt.of_sum_sum_smul_smulLeftCLM_iteratedLineDerivOp ?hg (M := m)
    (fun α hα ↦ ?_) (fun j ↦ hRS j ▸ h j) ?_ i
  case hg => exact fun i j α ↦ contMDiff_iff_contDiff.1 (d i j α.2).contMDiff
  · have hα' : α.1 ≤ m ∧ ∑ j, α.2 j = α.1 := by simpa [multiIndicesLE, Nat.lt_succ_iff] using hα
    exact hα'.2.le.trans hα'.1
  -- The principal symbols of the `∑_{|α| ≤ m} d_α ∂^α` are `σ(D' i j) = (-1) ^ m σ(D i j)`.
  have hσ (i j : ι) : TauCeti.principalSymbol (multiIndicesLE _ m)
      (fun α y ↦ 1 * (d i j α.2 y : ℂ)) (fun α ↦ b ∘ TauCeti.multiIndexWord α.2 ∘ Fin.rev) m x ξ =
        (-1 : ℂ) ^ m * (TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
          BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ) : ℂ) := by
    have h₁ := b.smoothPrincipalSymbol_eq_sum_coordinateCoeff ⟨D' i j, hD' i j⟩ x
      (innerSL ℝ ξ : E →L[ℝ] ℝ)
    have h₂ := LinearMap.IsFormalTranspose.smoothPrincipalSymbol_eq (D := ⟨D i j, hD i j⟩)
      (D' := ⟨D' i j, hD' i j⟩) (hT i j μ) (x := x) (innerSL ℝ ξ : E →L[ℝ] ℝ)
    have h₃ : (∑ α ∈ Finset.piAntidiag Finset.univ m, d i j α x * ∏ l, ⟪ξ, b l⟫ ^ α l : ℝ) =
        (-1) ^ m * TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
          BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ) :=
      h₁.symm.trans h₂
    rw [principalSymbol_multiIndexWord, h₃]
    push_cast
    ring
  exact Matrix.det_ne_zero_of_forall_eq_mul_ofReal (pow_ne_zero _ (by norm_num)) hσ hξ

/-- *Microlocal elliptic regularity for systems of differential operators on $`C^{\infty}(E)`*: if
$`R(j)` is the transpose $`\varphi \mapsto \sum_{i} S(i)(D(i, j)(\varphi))` of distributions
{lean}`S i` on {lean}`Ω` by differential operators $`D(i, j)` of order at most {lean}`m`, then
$`\operatorname{WF}(S(i)) \subseteq \left(\bigcup_j \operatorname{WF}(R(j))\right) \cup \operatorname{Char}(D)`
for every {lean}`i`, where $`\operatorname{Char}(D)` is the set of $`(x, \xi)` at which the matrix
of the principal symbols $`\sigma(D(i, j))(x, \langle \xi, \cdot \rangle)` is not invertible. -/
theorem waveFrontSet_subset_iUnion_waveFrontSet_union_of_forall_mem_differentialOperators
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i)) (i : ι) :
    (S i).waveFrontSet ⊆ (⋃ j, (R j).waveFrontSet) ∪
      {p | (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := p.1)
        BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
          (innerSL ℝ p.2 : E →L[ℝ] ℝ)).det = 0} := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hS⟩ := mem_waveFrontSet_iff.1 hp
  by_contra h
  simp only [mem_union, mem_iUnion, mem_waveFrontSet_iff, mem_ofPred_eq, not_or, not_exists,
    not_and, not_not] at h
  exact hS (IsMicrolocallySmoothAt.of_forall_mem_differentialOperators hD hR h.2
    (fun j ↦ h.1 j hx hξ) i)

/-- *Microlocal elliptic regularity for differential operators on $`C^{\infty}(E)`* (Hörmander I,
Theorem 8.3.1). Let {lean}`D` be a differential operator of order at most {lean}`m` on the smooth
functions on {lean}`E`, in Grothendieck's sense, and let {lean}`ξ` be noncharacteristic for
{lean}`D` at {lean}`x`: its principal symbol $`\sigma(D)(x, \langle \xi, \cdot \rangle)` does not
vanish. If {lean}`R` is the transpose $`\varphi \mapsto S(D(\varphi))` of a distribution {lean}`S`
on {lean}`Ω`, and {lean}`R` is microlocally smooth at $`(x, \xi)`, then so is {lean}`S`. This is the
system {name}`IsMicrolocallySmoothAt.of_forall_mem_differentialOperators` with one component. -/
theorem IsMicrolocallySmoothAt.of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {S R : 𝓓'(Ω, ℂ)}
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x ξ : E} (hξ : TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := x)
      BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ (innerSL ℝ ξ : E →L[ℝ] ℝ) ≠ 0)
    (h : R.IsMicrolocallySmoothAt x ξ) : S.IsMicrolocallySmoothAt x ξ :=
  IsMicrolocallySmoothAt.of_forall_mem_differentialOperators (ι := Unit) (D := fun _ _ ↦ D)
    (fun _ _ ↦ hD) (S := fun _ ↦ S) (R := fun _ ↦ R)
    (fun _ φ ψ f hf hψ ↦ by simpa using hR φ (ψ ()) f hf (hψ ())) (by simpa using hξ)
    (fun _ ↦ h) ()

/-- *Microlocal elliptic regularity for differential operators on $`C^{\infty}(E)`*: if {lean}`R` is
the transpose $`\varphi \mapsto S(D(\varphi))` of a distribution {lean}`S` on {lean}`Ω` by a
differential operator {lean}`D` of order at most {lean}`m`, then
$`\operatorname{WF}(S) \subseteq \operatorname{WF}(R) \cup \operatorname{Char}(D)`, where
$`\operatorname{Char}(D)` is the set of $`(x, \xi)` at which the principal symbol
$`\sigma(D)(x, \langle \xi, \cdot \rangle)` vanishes. -/
theorem waveFrontSet_subset_waveFrontSet_union_of_mem_differentialOperators
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    {S R : 𝓓'(Ω, ℂ)}
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f → R φ = S ψ) :
    S.waveFrontSet ⊆ R.waveFrontSet ∪ {p | TauCeti.smoothPrincipalSymbol 𝓘(ℝ, E) (x := p.1)
      BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ (innerSL ℝ p.2 : E →L[ℝ] ℝ) = 0} := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hS⟩ := mem_waveFrontSet_iff.1 hp
  refine or_iff_not_imp_right.2 fun hσ ↦ mem_waveFrontSet_iff.2 ⟨hx, hξ, fun h ↦ hS ?_⟩
  exact IsMicrolocallySmoothAt.of_mem_differentialOperators hD hR hσ h

end Distribution
