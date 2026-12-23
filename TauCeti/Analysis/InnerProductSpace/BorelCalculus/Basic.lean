/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.Fuglede
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation
public import TauCeti.MeasureTheory.MeasurableSpace.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel functional calculus of a normal operator

Let $`a` be a normal bounded operator on a complex Hilbert space $`H`. Its continuous functional
calculus {name}`cfcHom`, a star algebra homomorphism
$`C(\operatorname{spectrum}_{\mathbb{C}}(a), \mathbb{C}) \to_{\star a[\mathbb{C}]} (H \to_{L[\mathbb{C}]} H)`,
is a unital star representation of the continuous functions on the compact spectrum, so it has a
projection-valued measure
{name (full := TauCeti.ProjValMeasure.ofRepresentation)}`ProjValMeasure.ofRepresentation` of
{name}`cfcHom`. This is the *spectral measure* $`P` of $`a`, and
integration against it is the *Borel functional calculus*

$`f \mapsto f(a) = \int f \, dP`,

a unital star algebra homomorphism from the bounded Borel functions on the spectrum to the bounded
operators on $`H` which extends the continuous functional calculus. Its value on the indicator of a
Borel set $`B` is the spectral projection $`P(B)`, and the coordinate function recovers $`a` itself:
this is the spectral theorem for bounded normal operators in its projection-valued form.

The spectral measure is the only projection-valued measure on the spectrum that recovers the
continuous functional calculus (finite measures on the compact metrizable spectrum are regular,
so no regularity hypothesis is needed), and it charges every nonempty relatively open subset of
the spectrum. The spectral projection of a single point $`z` is the projection onto the eigenspace
of $`a` for $`z`, so exactly the eigenvalues carry point masses. By the
Fuglede–Putnam–Rosenblum theorem, an operator commutes with $`a` iff it
commutes with every spectral projection, equivalently with every value of the Borel calculus.

## Main declarations

* {forward}`ContinuousLinearMap.spectralPVM` $`a`: the spectral measure of a normal operator $`a`.
* {forward}`ContinuousLinearMap.borelCalculus` $`a`: the Borel functional calculus of $`a`, the
  integral against {forward}`ContinuousLinearMap.spectralPVM` of $`a`.
* {forward}`ContinuousLinearMap.continuous_borelCalculus`: continuity of
  {forward}`ContinuousLinearMap.borelCalculus` $`a` for the
  supremum norm on symbols.
* {forward}`ContinuousLinearMap.borelCalculus_ofContinuousMap`: the Borel calculus extends
  {name}`cfcHom`.
* {forward}`ContinuousLinearMap.spectrumId` and
  {forward}`ContinuousLinearMap.borelCalculus_spectrumId`: the coordinate function on the spectrum
  and its Borel calculus recovering $`a`.
* {forward}`ContinuousLinearMap.borelCalculus_indicator`: indicators give the spectral projections.
* {forward}`ContinuousLinearMap.eq_spectralPVM_iff`: uniqueness of the spectral measure.
* {forward}`ContinuousLinearMap.spectralPVM_proj_eq_zero_iff`: the spectral measure has full
  support.
* {forward}`ContinuousLinearMap.mul_spectralPVM_proj_preimage_singleton`,
  {forward}`ContinuousLinearMap.spectralPVM_proj_preimage_singleton_apply_eq_self_iff`,
  {forward}`ContinuousLinearMap.range_spectralPVM_proj_preimage_singleton`,
  {forward}`ContinuousLinearMap.spectralPVM_proj_preimage_singleton_eq_zero_iff`: the spectral
  projection of a point $`z` is the projection onto the eigenspace of $`z`, so it vanishes exactly
  when $`z` is not an eigenvalue.
* {forward}`ContinuousLinearMap.forall_commute_borelCalculus_iff`,
  {forward}`ContinuousLinearMap.forall_commute_spectralPVM_proj_iff`: the spectral commutant.
* {forward}`ContinuousLinearMap.isSelfAdjoint_borelCalculus_ofRealFunction`: real-valued symbols
  produce self-adjoint operators.
* {forward}`ContinuousLinearMap.borelCalculus_exp`: $`(\exp \circ f)(a) = \exp(f(a))`, where $`f(a)`
  is {forward}`ContinuousLinearMap.borelCalculus` of $`a` applied to $`f`.
* {forward}`ContinuousLinearMap.borelCalculus_mem_closure_span_spectralPVM_proj`,
  {forward}`ContinuousLinearMap.mem_closure_span_spectralPVM_proj`: $`f(a)` and $`a` lie in the norm
  closure of the complex linear span of the spectral projections of $`a`.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §IX.2.
* W. Rudin, _Functional Analysis_, 2nd ed., McGraw–Hill (1991), Theorems 12.23 and 12.24.
-/

public section

noncomputable section

open MeasureTheory TauCeti Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- The coordinate (identity) function $`z \mapsto z` on {lean}`spectrum ℂ a` as a bounded Borel
function. -/
def spectrumId {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : E →L[ℂ] E) : BoundedBorelFunction (spectrum ℂ a) :=
  BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))

/-- {lean}`spectrumId a` is the bounded Borel function of the restricted identity map on
{lean}`spectrum ℂ a`. -/
theorem spectrumId_eq_ofContinuousMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (a : E →L[ℂ] E) :
    a.spectrumId =
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) :=
  (rfl)

/-- The coordinate function {lean}`spectrumId a` evaluates to the subtype coercion
$`(z : \mathbb{C})`. -/
@[simp]
theorem spectrumId_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : E →L[ℂ] E) (z : spectrum ℂ a) :
    a.spectrumId z = z := by
  simp [spectrumId_eq_ofContinuousMap]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (a : H →L[ℂ] H) [IsStarNormal a]

/-- The *spectral measure* of a normal operator {lean}`a`: the projection-valued measure on its
spectrum of the continuous functional calculus {name}`cfcHom`. -/
def spectralPVM : ProjValMeasure (spectrum ℂ a) H :=
  ProjValMeasure.ofRepresentation (cfcHom (a := a) ‹_›)

/-- The *Borel functional calculus* $`f \mapsto f(a)` of a normal operator {lean}`a`: integration of
bounded Borel functions on the spectrum against the spectral measure of {lean}`a`. -/
def borelCalculus : BoundedBorelFunction (spectrum ℂ a) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  a.spectralPVM.integral

/-- Integration against the spectral measure is the Borel functional calculus. -/
@[simp]
theorem integral_spectralPVM : a.spectralPVM.integral = a.borelCalculus :=
  (rfl)

/-- The Borel functional calculus of a normal operator is continuous for the supremum norm on
symbols and the operator norm on {lean}`H →L[ℂ] H`. -/
@[fun_prop]
theorem continuous_borelCalculus : Continuous a.borelCalculus :=
  a.spectralPVM.continuous_integral

/-- The spectral measure is the projection-valued measure of {name}`cfcHom`. -/
theorem spectralPVM_eq_ofRepresentation :
    a.spectralPVM = ProjValMeasure.ofRepresentation (cfcHom (a := a) ‹_›) :=
  (rfl)

/-- *The Borel calculus extends the continuous calculus.* On a continuous function on the
spectrum, the Borel functional calculus agrees with {name}`cfcHom`. -/
@[simp]
theorem borelCalculus_ofContinuousMap (f : C(spectrum ℂ a, ℂ)) :
    a.borelCalculus (BoundedBorelFunction.ofContinuousMap f) = cfcHom ‹_› f :=
  ProjValMeasure.integral_ofRepresentation_ofContinuousMap _ f

/-- The diagonal measures of the spectral measure are the diagonal measures $`\mu_{\xi}` of
{lean}`a`. -/
@[simp]
theorem spectralPVM_diag (ξ : H) : a.spectralPVM.diag ξ = a.diagMeasure ξ :=
  (a.eq_diagMeasure_iff ξ _).2 fun f => by
    simpa using a.spectralPVM.integral_diag_eq_inner_integral
      (BoundedBorelFunction.ofContinuousMap f) ξ

/-- The {name}`cfc` form of {name}`borelCalculus_ofContinuousMap`: for {lean}`f` continuous on the
spectrum, the Borel calculus of the restriction of {lean}`f` to the spectrum is {lean}`cfc f a`. -/
theorem borelCalculus_ofContinuousMap_domRestrict (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ a) := by cfc_cont_tac) :
    a.borelCalculus (BoundedBorelFunction.ofContinuousMap
      ⟨(spectrum ℂ a).domRestrict f, hf.domRestrict⟩) = cfc f a := by
  rw [borelCalculus_ofContinuousMap, cfc_apply f a]

/-- *Spectral theorem for normal operators.* The Borel calculus of the coordinate function on
the spectrum is {lean}`a` itself, that is, $`a = \int z \, dP(z)`. -/
@[simp]
theorem borelCalculus_spectrumId :
    a.borelCalculus a.spectrumId = a := by
  rw [spectrumId_eq_ofContinuousMap, borelCalculus_ofContinuousMap, cfcHom_id]

/-- Evaluating the Borel functional calculus at a constant scalar symbol gives that scalar
multiple of the identity. -/
@[simp]
theorem borelCalculus_algebraMap (c : ℂ) :
    a.borelCalculus (algebraMap ℂ (BoundedBorelFunction (spectrum ℂ a)) c) =
      c • (1 : H →L[ℂ] H) := by
  rw [← a.integral_spectralPVM, ProjValMeasure.integral_algebraMap]

/-- The Borel calculus of the indicator of a Borel set {lean}`B` is the spectral projection $`P(B)`.
-/
@[simp]
theorem borelCalculus_indicator {B : Set (spectrum ℂ a)} (hB : MeasurableSet B) :
    a.borelCalculus (BoundedBorelFunction.indicator B hB 1) = a.spectralPVM.proj B hB :=
  a.spectralPVM.integral_indicator hB

/-- Diagonal matrix elements of the Borel calculus are integrals against the diagonal measures:
$`\langle \xi, f(a) \xi \rangle = \int f \, d\mu_\xi`. -/
theorem inner_borelCalculus_self (f : BoundedBorelFunction (spectrum ℂ a)) (ξ : H) :
    ⟪ξ, a.borelCalculus f ξ⟫_ℂ = ∫ x, f x ∂(a.diagMeasure ξ) := by
  simpa using (a.spectralPVM.integral_diag_eq_inner_integral f ξ).symm

/-- *Vector norm identity* for the Borel calculus: $`\|f(a) \xi\|^2 = \int |f|^2 \, d\mu_\xi`. -/
theorem norm_sq_borelCalculus_apply (f : BoundedBorelFunction (spectrum ℂ a)) (ξ : H) :
    ‖a.borelCalculus f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(a.diagMeasure ξ) := by
  simpa using a.spectralPVM.norm_sq_integral_apply f ξ

/-- A bound $`\|f x\| \le M` on the spectrum bounds the operator norm of $`f(a)` by {lean}`M`. -/
theorem norm_borelCalculus_le {f : BoundedBorelFunction (spectrum ℂ a)} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M) : ‖a.borelCalculus f‖ ≤ M :=
  a.spectralPVM.norm_integral_le hM hf

/-- A bound $`\|f x\| \le M` on the spectrum gives $`\|f(a) \xi\| \le M \|\xi\|` for every vector
{lean}`ξ`. -/
theorem norm_borelCalculus_apply_le {f : BoundedBorelFunction (spectrum ℂ a)} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) (ξ : H) : ‖a.borelCalculus f ξ‖ ≤ M * ‖ξ‖ :=
  (le_opNorm _ ξ).trans (by gcongr; exact a.norm_borelCalculus_le hM hf)

/-- *Almost-everywhere invariance.* Bounded Borel functions that agree almost everywhere for
every diagonal measure $`\mu_{\xi}` of {lean}`a` have the same Borel calculus. -/
theorem borelCalculus_congr_ae {f g : BoundedBorelFunction (spectrum ℂ a)}
    (h : ∀ ξ, ⇑f =ᵐ[a.diagMeasure ξ] g) : a.borelCalculus f = a.borelCalculus g :=
  a.spectralPVM.integral_congr_ae ((a.spectralPVM.eventually_ae_iff _).2 fun ξ => by
    rw [spectralPVM_diag]
    exact h ξ)

/-- Any two values of the Borel calculus of {lean}`a` commute. -/
theorem commute_borelCalculus_borelCalculus (f g : BoundedBorelFunction (spectrum ℂ a)) :
    Commute (a.borelCalculus f) (a.borelCalculus g) :=
  (Commute.all f g).map a.borelCalculus

/-- *Spectral commutant.* An operator commutes with every spectral projection of a normal operator
{lean}`a` iff it commutes with {lean}`a`. One direction is the Fuglede–Putnam–Rosenblum theorem: an
operator commuting with {lean}`a` also commutes with {lean}`star a`, hence with the continuous
functional calculus of {lean}`a`. -/
theorem forall_commute_spectralPVM_proj_iff (b : H →L[ℂ] H) :
    (∀ B hB, Commute b (a.spectralPVM.proj B hB)) ↔ Commute b a := by
  rw [spectralPVM_eq_ofRepresentation, ProjValMeasure.forall_commute_proj_ofRepresentation_iff]
  refine ⟨fun h => cfcHom_id (R := ℂ) (a := a) ‹_› ▸ h _, fun h f => ?_⟩
  exact (h.symm.cfcHom ‹_› (IsStarNormal.commute_star_left ‹_› h.symm) f).symm

/-- *Spectral commutant.* An operator commutes with every value of the Borel calculus of a
normal operator {lean}`a` iff it commutes with {lean}`a`. -/
theorem forall_commute_borelCalculus_iff (b : H →L[ℂ] H) :
    (∀ f, Commute b (a.borelCalculus f)) ↔ Commute b a := by
  rw [← integral_spectralPVM, ProjValMeasure.forall_commute_integral_iff,
    forall_commute_spectralPVM_proj_iff]

/-- Every value of the Borel calculus of {lean}`a` commutes with {lean}`a`. -/
theorem commute_borelCalculus (f : BoundedBorelFunction (spectrum ℂ a)) :
    Commute a (a.borelCalculus f) :=
  (a.forall_commute_borelCalculus_iff a).2 (Commute.refl a) f

/-- *Uniqueness of the spectral measure.* A projection-valued measure on the spectrum of a normal
operator {lean}`a` is its spectral measure iff integrating continuous functions against it gives the
continuous functional calculus of {lean}`a`. -/
theorem eq_spectralPVM_iff (P : ProjValMeasure (spectrum ℂ a) H) :
    P = a.spectralPVM ↔
      ∀ f : C(spectrum ℂ a, ℂ), P.integral (BoundedBorelFunction.ofContinuousMap f) =
        cfcHom ‹_› f :=
  ProjValMeasure.eq_ofRepresentation_iff _ P fun _ => inferInstance

/-- *Full support of the spectral measure.* The spectral projection of a nonempty relatively
open subset of the spectrum of a normal operator is nonzero. -/
theorem spectralPVM_proj_ne_zero {U : Set (spectrum ℂ a)} (hU : IsOpen U) (hne : U.Nonempty) :
    a.spectralPVM.proj U hU.measurableSet ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hne
  -- An Urysohn function `g` with `g x = 1` vanishing off `U` satisfies `g = g · 𝟙_U`.
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_singleton (Set.disjoint_singleton_right.2 fun hx' => hx' hx)
  let gc : C(spectrum ℂ a, ℂ) := ⟨fun y => g y, by fun_prop⟩
  have hmul : BoundedBorelFunction.ofContinuousMap gc =
      BoundedBorelFunction.ofContinuousMap gc *
        BoundedBorelFunction.indicator U hU.measurableSet 1 := by
    ext y
    by_cases hy : y ∈ U
    · simp [hy]
    · simp [hy, gc, hg0 hy]
  -- Hence `cfcHom gc = cfcHom gc * P(U) = 0`, contradicting injectivity of `cfcHom`.
  have hzero : cfcHom (a := a) ‹_› gc = cfcHom (a := a) ‹_› (0 : C(spectrum ℂ a, ℂ)) := by
    rw [← borelCalculus_ofContinuousMap, hmul, map_mul, borelCalculus_indicator, h0, mul_zero,
      map_zero]
  have := congr($(cfcHom_injective (a := a) ‹_› hzero) x)
  simp [gc, hg1 rfl] at this

/-- The spectral projection of a relatively open subset of the spectrum of a normal operator
vanishes iff the subset is empty. -/
theorem spectralPVM_proj_eq_zero_iff {U : Set (spectrum ℂ a)} (hU : IsOpen U) :
    a.spectralPVM.proj U hU.measurableSet = 0 ↔ U = ∅ := by
  refine ⟨fun h => Set.not_nonempty_iff_eq_empty.1 fun hne => a.spectralPVM_proj_ne_zero hU hne h,
    ?_⟩
  rintro rfl
  exact a.spectralPVM.proj_empty

/-- *Spectral projections of points.* The spectral projection of a point {lean}`z` takes values in
the eigenspace of {lean}`a` for {lean}`z`: $`a P(\{z\}) = z P(\{z\})`. -/
theorem mul_spectralPVM_proj_preimage_singleton (z : ℂ) :
    a * a.spectralPVM.proj (Subtype.val ⁻¹' {z})
        (measurableSet_preimage_val_singleton z) =
      z • a.spectralPVM.proj (Subtype.val ⁻¹' {z})
        (measurableSet_preimage_val_singleton z) := by
  have hS := measurableSet_preimage_val_singleton (p := (· ∈ spectrum ℂ a)) z
  -- On the preimage of `{z}` the coordinate function is the constant `z`.
  have hmul : a.spectrumId * BoundedBorelFunction.indicator _ hS 1 =
      z • BoundedBorelFunction.indicator _ hS 1 := by
    ext w
    by_cases hw : (w : ℂ) = z <;> simp [hw]
  calc a * a.spectralPVM.proj _ hS
      = a.borelCalculus a.spectrumId *
        a.borelCalculus (BoundedBorelFunction.indicator _ hS 1) := by
        rw [borelCalculus_spectrumId, borelCalculus_indicator]
    _ = z • a.spectralPVM.proj _ hS := by
        rw [← map_mul, hmul, map_smul, borelCalculus_indicator]

/-- *Point projections fix the eigenvectors.* The spectral projection of a point {lean}`z` fixes
{lean}`ξ` exactly when {lean}`ξ` lies in the eigenspace of {lean}`a` for {lean}`z`. -/
theorem spectralPVM_proj_preimage_singleton_apply_eq_self_iff (z : ℂ) (ξ : H) :
    a.spectralPVM.proj (Subtype.val ⁻¹' {z})
        (measurableSet_preimage_val_singleton z) ξ = ξ ↔ a ξ = z • ξ := by
  have hS := measurableSet_preimage_val_singleton (p := (· ∈ spectrum ℂ a)) z
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using congr($(a.mul_spectralPVM_proj_preimage_singleton z) ξ)
  -- Conversely, `(w - z)(a) ξ = 0`, so the diagonal measure of `ξ` lives on the point `z`.
  have hf : a.spectralPVM.integral (a.spectrumId - z • 1) ξ = 0 := by
    simp [integral_spectralPVM, h]
  rw [ProjValMeasure.integral_apply_eq_zero_iff] at hf
  have hc : a.spectralPVM.diag ξ (Subtype.val ⁻¹' {z})ᶜ = 0 :=
    ae_iff.mp (hf.mono fun w hw => by simpa [sub_eq_zero] using hw)
  have h0 : a.spectralPVM.proj _ hS.compl ξ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ProjValMeasure.norm_sq_proj_apply, hc,
      ENNReal.toReal_zero]
  rw [ProjValMeasure.proj_compl _ _ hS] at h0
  have h1 : ξ - a.spectralPVM.proj _ hS ξ = 0 := by simpa using h0
  exact (sub_eq_zero.mp h1).symm

/-- *Points carry spectral mass exactly at eigenvalues.* The spectral projection of a point
{lean}`z` vanishes exactly when {lean}`z` is not an eigenvalue of the normal operator {lean}`a`. -/
theorem spectralPVM_proj_preimage_singleton_eq_zero_iff (z : ℂ) :
    a.spectralPVM.proj (Subtype.val ⁻¹' {z})
        (measurableSet_preimage_val_singleton z) = 0 ↔
      ∀ x, a x = z • x → x = 0 := by
  refine ⟨fun h x hx => ?_, fun hz => ?_⟩
  · rw [← (a.spectralPVM_proj_preimage_singleton_apply_eq_self_iff z x).mpr hx, h,
      zero_apply]
  · ext ξ
    exact hz _ (by simpa using congr($(a.mul_spectralPVM_proj_preimage_singleton z) ξ))

/-- *Point masses are eigenspaces.* The spectral projection of a point {lean}`z` projects onto the
eigenspace of {lean}`a` at {lean}`z`. -/
theorem range_spectralPVM_proj_preimage_singleton (z : ℂ) :
    LinearMap.range (a.spectralPVM.proj (Subtype.val ⁻¹' {z})
        (measurableSet_preimage_val_singleton z) : H →ₗ[ℂ] H) =
      Module.End.eigenspace (a : H →ₗ[ℂ] H) z := by
  ext ξ
  rw [Module.End.mem_eigenspace_iff, coe_coe,
    ← a.spectralPVM_proj_preimage_singleton_apply_eq_self_iff]
  refine ⟨?_, fun h => ⟨ξ, h⟩⟩
  rintro ⟨η, rfl⟩
  exact a.spectralPVM.proj_apply_proj _ _ η

/-- The Borel functional calculus sends real-valued symbols to self-adjoint operators. -/
theorem isSelfAdjoint_borelCalculus_ofRealFunction (g : spectrum ℂ a → ℝ) (hg : Measurable g)
    (hbound) :
    IsSelfAdjoint (a.borelCalculus (BoundedBorelFunction.ofRealFunction g hg hbound)) := by
  rw [← a.integral_spectralPVM]
  exact a.spectralPVM.isSelfAdjoint_integral_ofRealFunction g hg hbound

/-- *Exponential compatibility of the Borel functional calculus.* For every bounded Borel symbol
{lean}`f` on the spectrum of a normal operator {lean}`a`, $`(\exp f)(a) = \exp (f(a))`. -/
theorem borelCalculus_exp (f : BoundedBorelFunction (spectrum ℂ a)) :
    a.borelCalculus (NormedSpace.exp f) = NormedSpace.exp (a.borelCalculus f) := by
  rw [← a.integral_spectralPVM]
  exact a.spectralPVM.integral_exp f

/-- Every value of the Borel calculus of {lean}`a` lies in the operator-norm closure of the complex
linear span of the spectral projections of {lean}`a`. -/
theorem borelCalculus_mem_closure_span_spectralPVM_proj
    (f : BoundedBorelFunction (spectrum ℂ a)) :
    a.borelCalculus f ∈
      closure (Submodule.span ℂ {p | ∃ B hB, a.spectralPVM.proj B hB = p} : Set (H →L[ℂ] H)) := by
  rw [← a.integral_spectralPVM]
  exact a.spectralPVM.integral_mem_closure_span_proj f

/-- *Norm-approximation spectral theorem.* Every normal operator lies in the operator-norm
closure of the complex linear span of its spectral projections. -/
theorem mem_closure_span_spectralPVM_proj :
    a ∈ closure (Submodule.span ℂ {p | ∃ B hB, a.spectralPVM.proj B hB = p} : Set (H →L[ℂ] H)) :=
  Set.mem_of_eq_of_mem a.borelCalculus_spectrumId.symm
    (a.borelCalculus_mem_closure_span_spectralPVM_proj _)

end ContinuousLinearMap
