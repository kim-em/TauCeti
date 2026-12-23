/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.Normed.Operator.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of Hilbert–Schmidt operators

Let $`E`, $`F`, $`G` be Hilbert spaces over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. The
composite $`S T` of Hilbert–Schmidt operators $`T : E \to F` and $`S : F \to G` is trace class, with

$`\|S T\|_1 \le \|S\|_{\mathrm{HS}} \|T\|_{\mathrm{HS}}`.

Expanding the middle space in a Hilbert basis $`(c_i)` writes the composite as the nuclear series
$`S T = \sum_i \langle T^\dagger c_i, \cdot \rangle S c_i`, and Cauchy–Schwarz bounds
$`\sum_i \|T^\dagger c_i\| \|S c_i\|` by the square roots of the Hilbert–Schmidt energies of
$`T^\dagger` and $`S`. The trace of a product of two Hilbert–Schmidt operators $`S : F \to E`,
$`T : E \to F` is then the sum

$`\operatorname{Tr}(S T) = \sum_i \langle T^\dagger c_i, S c_i \rangle = \sum_j \langle S^\dagger e_j, T e_j \rangle`

along any Hilbert basis $`(c_i)` of $`F` or $`(e_j)` of $`E`, the second sum converging absolutely,
and $`\operatorname{Tr}(S(T)) = \operatorname{Tr}(T(S))`. For $`S, T : E \to F` the trace
$`\operatorname{Tr}(S^\dagger T) = \sum_j \langle S e_j, T e_j \rangle` is the Hilbert–Schmidt
pairing, and $`\operatorname{Tr}(T^\dagger T) = \|T\|_{\mathrm{HS}}^2`.

## Main results

* {forward}`ContinuousLinearMap.hasSum_rankOne_comp`:
  $`S T = \sum_i \langle T^\dagger c_i, \cdot \rangle S c_i` in operator norm when the coefficients
  are absolutely summable.
* {forward}`ContinuousLinearMap.nuclearENorm_comp_le`: $`\nu(S T) \le E_c(S)^{1/2} E_b(T)^{1/2}`,
  with no hypothesis on $`S` or $`T`.
* {forward}`TauCeti.OperatorIdealFamily.gauge_traceClass_comp_le`: the same bound for the
  trace-class and Hilbert–Schmidt gauges.
* {forward}`TauCeti.OperatorIdealFamily.comp_mem_traceClass`: the composite of two Hilbert–Schmidt
  operators is trace class.
* {forward}`ContinuousLinearMap.toReal_nuclearENorm_comp_le`:
  $`\|S T\|_1 \le \|S\|_{\mathrm{HS}} \|T\|_{\mathrm{HS}}`.
* {forward}`TauCeti.hilbertSchmidtCompL`: composition as a bounded bilinear map from the normed
  Hilbert–Schmidt carriers into the normed trace-class carrier, of norm at most $`1`.
* {forward}`ContinuousLinearMap.hasSum_inner_adjoint_apply_apply_trace_comp_right`:
  $`\operatorname{Tr}(S T) = \sum_i \langle T^\dagger c_i, S c_i \rangle` along a Hilbert basis of
  the middle space.
* {forward}`ContinuousLinearMap.hasSum_inner_adjoint_apply_apply_trace_comp_left`:
  $`\operatorname{Tr}(S T) = \sum_j \langle S^\dagger e_j, T e_j \rangle`, and
  {forward}`ContinuousLinearMap.summable_norm_inner_adjoint_apply_apply`: the sum converges
  absolutely.
* {forward}`ContinuousLinearMap.trace_comp_comm_of_mem_hilbertSchmidt`:
  $`\operatorname{Tr}(S(T)) = \operatorname{Tr}(T(S))`, and
  {forward}`ContinuousLinearMap.norm_trace_comp_le`:
  $`|\operatorname{Tr}(S T)| \le \|S\|_{\mathrm{HS}} \|T\|_{\mathrm{HS}}`.
* {forward}`ContinuousLinearMap.hasSum_inner_apply_apply_trace_adjoint_comp`: the Hilbert–Schmidt
  pairing $`\operatorname{Tr}(S^\dagger T) = \sum_j \langle S e_j, T e_j \rangle`, and
  {forward}`ContinuousLinearMap.trace_adjoint_comp_self`:
  $`\operatorname{Tr}(T^\dagger T) = \|T\|_{\mathrm{HS}}^2`.
* {forward}`ContinuousLinearMap.nuclearENorm_adjoint_comp_self`:
  $`\|T^\dagger T\|_1 = \|T\|_{\mathrm{HS}}^2`, in $`\mathbb{R}\ge0\infty`, with no finiteness
  hypothesis.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, first edition, AMS, 2009, §6.3,
  Lemma 6.13.
* M. Reed, B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, §VI.6.
-/

public section

open InnerProductSpace TauCeti TauCeti.OperatorIdealFamily
open scoped InnerProductSpace ENNReal NNReal

universe u v w x

variable {𝕜 : Type u} [RCLike 𝕜]

namespace ContinuousLinearMap

/-! ### The composite as a nuclear series -/

variable {E : Type v} {F : Type w} {G : Type x}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] {ι κ : Type*}

/-- *A composite as a nuclear series.* For $`T : E \to F`, $`S : F \to G` and a Hilbert basis
$`(c_i)` of {lean}`F` with $`\sum_i \|T^\dagger c_i\| \|S c_i\| < \infty`, the composite is the
operator-norm sum $`S T = \sum_i \langle T^\dagger c_i, \cdot \rangle S c_i`. -/
theorem hasSum_rankOne_comp (S : F →L[𝕜] G) (T : E →L[𝕜] F) (c : HilbertBasis κ 𝕜 F)
    (h : Summable fun i ↦ ‖adjoint T (c i)‖ * ‖S (c i)‖) :
    HasSum (fun i ↦ rankOne 𝕜 (S (c i)) (adjoint T (c i))) (S ∘L T) := by
  -- The series is absolutely summable, so it has a sum once `G` is replaced by its completion.
  -- Composing with the embedding `j` of `G` into its completion is isometric, so the sum pulls
  -- back.
  let j : G →L[𝕜] UniformSpace.Completion G := UniformSpace.Completion.toComplL
  have hj : Topology.IsInducing (compL 𝕜 E G _ j) :=
    (AddMonoidHomClass.isometry_of_norm _ fun A ↦ norm_toComplL_comp A).isUniformInducing.isInducing
  have hs : Summable fun i ↦ rankOne 𝕜 (j (S (c i))) (adjoint T (c i)) :=
    Summable.of_norm (by simpa [j, mul_comm] using h)
  rw [← hj.hasSum_iff]
  convert hs.hasSum using 1
  · ext i y
    simp [j]
  ext y
  -- Expanding `T y = ∑ᵢ ⟪cᵢ, T y⟫ cᵢ` and applying `j S` gives the series evaluated at `y`.
  have h₁ : HasSum (fun i ↦ rankOne 𝕜 (j (S (c i))) (adjoint T (c i)) y) (j (S (T y))) := by
    simpa [adjoint_inner_left, c.repr_apply_apply] using (c.hasSum_repr (T y)).mapL (j ∘L S)
  simpa using h₁.unique (hs.hasSum.mapL (apply 𝕜 _ y))

omit [CompleteSpace E] [CompleteSpace F] in
/-- *The trace norm of a composite.* For $`T : E \to F`, $`S : F \to G` and Hilbert bases {lean}`b`
of {lean}`E` and {lean}`c` of {lean}`F`, $`\nu(S T) \le E_c(S)^{1/2} E_b(T)^{1/2}`. There is no
hypothesis on {lean}`S` or {lean}`T`: the right-hand side is infinite unless both have finite
Hilbert–Schmidt energy or one of them is zero. -/
theorem nuclearENorm_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    (S ∘L T).nuclearENorm ≤
      S.hilbertSchmidtEnergy c ^ (1 / 2 : ℝ) * T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by
  have : CompleteSpace E := b.completeSpace
  have : CompleteSpace F := c.completeSpace
  have hbound := tsum_enorm_apply_mul_enorm_apply_le (adjoint T) S c
  rw [hilbertSchmidtEnergy_adjoint T b c, mul_comm] at hbound
  rcases eq_or_ne (∑' i, ‖adjoint T (c i)‖ₑ * ‖S (c i)‖ₑ) ∞ with htop | hne
  · rw [htop, top_le_iff] at hbound
    exact hbound ▸ le_top
  have h : Summable fun i ↦ ‖adjoint T (c i)‖ * ‖S (c i)‖ := by
    simpa using ENNReal.summable_toReal hne
  calc (S ∘L T).nuclearENorm
      ≤ ∑' i, (rankOne 𝕜 (S (c i)) (adjoint T (c i))).nuclearENorm :=
        nuclearENorm_le_tsum_of_hasSum (hasSum_rankOne_comp S T c h)
    _ = ∑' i, ‖adjoint T (c i)‖ₑ * ‖S (c i)‖ₑ := by simp [nuclearENorm_rankOne, mul_comm]
    _ ≤ _ := hbound

end ContinuousLinearMap

/-! ### Membership and the ideal bound -/

namespace TauCeti.OperatorIdealFamily

variable {E : Type v} {F : Type w} {G : Type x}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- *The Hilbert–Schmidt product bound* for the ideal gauges: the trace-class gauge of $`S T` is
at most the product of the Hilbert–Schmidt gauges of {lean}`S` and {lean}`T`. -/
theorem gauge_traceClass_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (traceClass.{u, v, x} 𝕜).gauge (S ∘L T) ≤
      (hilbertSchmidt.{u, w, x} 𝕜).gauge S * (hilbertSchmidt.{u, v, w} 𝕜).gauge T := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [gauge_traceClass, gauge_hilbertSchmidt S c, gauge_hilbertSchmidt T b]
  exact S.nuclearENorm_comp_le T b c

/-- *Products of Hilbert–Schmidt operators are trace class.* -/
theorem comp_mem_traceClass {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S ∈ ((hilbertSchmidt.{u, w, x} 𝕜).operatorGauge F G).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    S ∘L T ∈ ((traceClass.{u, v, x} 𝕜).operatorGauge E G).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hS hT ⊢
  exact (gauge_traceClass_comp_le S T).trans_lt (ENNReal.mul_lt_top hS hT)

end TauCeti.OperatorIdealFamily

namespace ContinuousLinearMap

variable {E : Type v} {F : Type w} {G : Type x}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- *The Hilbert–Schmidt product bound* $`\|S T\|_1 \le \|S\|_{\mathrm{HS}} \|T\|_{\mathrm{HS}}` for
Hilbert–Schmidt operators $`T : E \to F` and $`S : F \to G`. -/
theorem toReal_nuclearENorm_comp_le {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S ∈ ((hilbertSchmidt.{u, w, x} 𝕜).operatorGauge F G).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    (S ∘L T).nuclearENorm.toReal ≤ S.hilbertSchmidtNorm * T.hilbertSchmidtNorm := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hS hT
  rw [← toReal_gauge_hilbertSchmidt.{u, w, x} S, ← toReal_gauge_hilbertSchmidt.{u, v, w} T,
    ← ENNReal.toReal_mul, ← gauge_traceClass.{u, v, x}]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hS.ne hT.ne) (gauge_traceClass_comp_le S T)

end ContinuousLinearMap

/-! ### Composition on the normed carriers -/

namespace TauCeti

variable (𝕜)
variable (E : Type v) (F : Type w) (G : Type x)
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- *Composition of Hilbert–Schmidt operators* as a bounded bilinear map from the normed
Hilbert–Schmidt carriers into the normed trace-class carrier, of norm at most $`1`
({forward}`TauCeti.norm_hilbertSchmidtCompL_le`). -/
noncomputable def hilbertSchmidtCompL :
    ((hilbertSchmidt.{u, w, x} 𝕜).operatorGauge F G).Carrier →L[𝕜]
      ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier →L[𝕜]
        ((traceClass.{u, v, x} 𝕜).operatorGauge E G).Carrier :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun S T ↦ ⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap,
        comp_mem_traceClass S.mem_finiteSubmodule T.mem_finiteSubmodule⟩)
      (fun _ _ _ ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.add_comp _ _ _))
      (fun _ _ _ ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.smul_comp _ _ _))
      (fun _ _ _ ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add _ _ _))
      (fun _ _ _ ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smul _ _ _)))
    1 fun S T ↦ by
      simpa [OperatorGauge.Carrier.norm_def] using
        ContinuousLinearMap.toReal_nuclearENorm_comp_le S.mem_finiteSubmodule
          T.mem_finiteSubmodule

variable {𝕜 E F G}

/-- {name}`TauCeti.hilbertSchmidtCompL` composes the underlying operators. -/
@[simp]
theorem toContinuousLinearMap_hilbertSchmidtCompL
    (S : ((hilbertSchmidt.{u, w, x} 𝕜).operatorGauge F G).Carrier)
    (T : ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier) :
    (hilbertSchmidtCompL 𝕜 E F G S T).toContinuousLinearMap =
      S.toContinuousLinearMap ∘L T.toContinuousLinearMap :=
  (rfl)

/-- Composition of Hilbert–Schmidt operators has norm at most $`1` into the trace class. -/
theorem norm_hilbertSchmidtCompL_le : ‖hilbertSchmidtCompL 𝕜 E F G‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end TauCeti

/-! ### The trace of a product of Hilbert–Schmidt operators -/

namespace ContinuousLinearMap

variable {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {ι κ : Type*}
  {S : F →L[𝕜] E} {T : E →L[𝕜] F}

/-- *The trace of a product through the middle space.* For Hilbert–Schmidt operators $`T : E \to F`
and $`S : F \to E` and any Hilbert basis $`(c_i)` of {lean}`F`,
$`\operatorname{Tr}(S T) = \sum_i \langle T^\dagger c_i, S c_i \rangle`. -/
theorem hasSum_inner_adjoint_apply_apply_trace_comp_right
    (hS : S ∈ ((hilbertSchmidt.{u, w, v} 𝕜).operatorGauge F E).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (c : HilbertBasis κ 𝕜 F) :
    HasSum (fun i ↦ ⟪adjoint T (c i), S (c i)⟫_𝕜) (S ∘L T).trace := by
  have h := summable_norm_apply_mul_norm_apply (adjoint T) S c
    ((mem_finiteSubmodule_hilbertSchmidt_iff _ c).1 (adjoint_mem_hilbertSchmidt hT))
    ((mem_finiteSubmodule_hilbertSchmidt_iff _ c).1 hS)
  rw [trace_eq_tsum_of_hasSum_rankOne h (hasSum_rankOne_comp S T c h)]
  exact (h.of_norm_bounded fun _ ↦ norm_inner_le_norm _ _).hasSum

/-- *The trace of a product of Hilbert–Schmidt operators.* For Hilbert–Schmidt operators
$`T : E \to F` and $`S : F \to E` and any Hilbert basis $`(e_j)` of {lean}`E`,
$`\operatorname{Tr}(S T) = \sum_j \langle S^\dagger e_j, T e_j \rangle`. The sum converges
absolutely by {forward}`ContinuousLinearMap.summable_norm_inner_adjoint_apply_apply`. -/
theorem hasSum_inner_adjoint_apply_apply_trace_comp_left
    (hS : S ∈ ((hilbertSchmidt.{u, w, v} 𝕜).operatorGauge F E).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun j ↦ ⟪adjoint S (b j), T (b j)⟫_𝕜) (S ∘L T).trace := by
  simpa [adjoint_inner_left] using hasSum_inner_apply_trace b (comp_mem_traceClass hS hT)

/-- The sum $`\sum_j \langle S^\dagger e_j, T e_j \rangle` computing $`\operatorname{Tr}(S(T))`
converges absolutely. -/
theorem summable_norm_inner_adjoint_apply_apply
    (hS : S ∈ ((hilbertSchmidt.{u, w, v} 𝕜).operatorGauge F E).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    Summable fun j ↦ ‖⟪adjoint S (b j), T (b j)⟫_𝕜‖ :=
  (summable_norm_apply_mul_norm_apply (adjoint S) T b
    ((mem_finiteSubmodule_hilbertSchmidt_iff _ b).1 (adjoint_mem_hilbertSchmidt hS))
    ((mem_finiteSubmodule_hilbertSchmidt_iff _ b).1 hT)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_inner_le_norm _ _

/-- *Cyclicity for Hilbert–Schmidt operators.* For Hilbert–Schmidt operators $`T : E \to F` and
$`S : F \to E`, $`\operatorname{Tr}(S(T)) = \operatorname{Tr}(T(S))`. Neither factor need be trace
class. -/
theorem trace_comp_comm_of_mem_hilbertSchmidt
    (hS : S ∈ ((hilbertSchmidt.{u, w, v} 𝕜).operatorGauge F E).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    (S ∘L T).trace = (T ∘L S).trace := by
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  refine (hasSum_inner_adjoint_apply_apply_trace_comp_right hS hT c).unique ?_
  simpa [adjoint_inner_left] using hasSum_inner_apply_trace c (comp_mem_traceClass hT hS)

/-- The trace of a product of Hilbert–Schmidt operators is bounded by the product of their
Hilbert–Schmidt norms: $`|\operatorname{Tr}(S T)| \le \|S\|_{\mathrm{HS}} \|T\|_{\mathrm{HS}}`. -/
theorem norm_trace_comp_le
    (hS : S ∈ ((hilbertSchmidt.{u, w, v} 𝕜).operatorGauge F E).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    ‖(S ∘L T).trace‖ ≤ S.hilbertSchmidtNorm * T.hilbertSchmidtNorm :=
  (norm_trace_le (comp_mem_traceClass hS hT)).trans (toReal_nuclearENorm_comp_le hS hT)

/-! ### The Hilbert–Schmidt pairing -/

variable {S T : E →L[𝕜] F}

/-- *The Hilbert–Schmidt pairing as a trace.* For Hilbert–Schmidt operators $`S, T : E \to F` and
any Hilbert basis $`(e_j)` of {lean}`E`,
$`\operatorname{Tr}(S^\dagger T) = \sum_j \langle S e_j, T e_j \rangle`, and the sum converges
absolutely ({forward}`ContinuousLinearMap.summable_norm_inner_apply_apply`). -/
theorem hasSum_inner_apply_apply_trace_adjoint_comp
    (hS : S ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun j ↦ ⟪S (b j), T (b j)⟫_𝕜) (adjoint S ∘L T).trace := by
  simpa using
    hasSum_inner_adjoint_apply_apply_trace_comp_left (adjoint_mem_hilbertSchmidt hS) hT b

/-- The sum $`\sum_j \langle S e_j, T e_j \rangle` of the Hilbert–Schmidt pairing converges
absolutely. -/
theorem summable_norm_inner_apply_apply
    (hS : S ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    Summable fun j ↦ ‖⟪S (b j), T (b j)⟫_𝕜‖ := by
  simpa using summable_norm_inner_adjoint_apply_apply (adjoint_mem_hilbertSchmidt hS) hT b

/-- *The trace of $`T^\dagger T`* is the squared Hilbert–Schmidt norm of {lean}`T`. -/
theorem trace_adjoint_comp_self
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    (adjoint T ∘L T).trace = ((T.hilbertSchmidtNorm ^ 2 : ℝ) : 𝕜) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hsum := T.hasSum_sq_norm_apply b ((mem_finiteSubmodule_hilbertSchmidt_iff T b).1 hT)
  refine (hasSum_inner_apply_apply_trace_adjoint_comp hT hT b).unique ?_
  simpa [inner_self_eq_norm_sq_to_K] using hsum.mapL (RCLike.ofRealCLM (K := 𝕜))

/-! ### The trace norm of a Gram operator -/

/-- *The diagonal entries of a Gram operator*, truncated in $`\mathbb{R}\ge0\infty`: the real part
of $`\langle x, A^\dagger A x \rangle` is $`\|A x\|^2`. -/
theorem ofReal_re_inner_adjoint_comp_self_apply (A : E →L[𝕜] F) (x : E) :
    ENNReal.ofReal (RCLike.re ⟪x, (adjoint A ∘L A) x⟫_𝕜) = ‖A x‖ₑ ^ 2 := by
  rw [← apply_norm_sq_eq_inner_adjoint_right, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- *The trace norm of a Gram operator* is the Hilbert–Schmidt energy:
$`\|A^\dagger A\|_1 = \|A\|_{\mathrm{HS}}^2`, as an identity in $`\mathbb{R}\ge0\infty` with no
finiteness hypothesis. -/
theorem nuclearENorm_adjoint_comp_self (A : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (adjoint A ∘L A).nuclearENorm = A.hilbertSchmidtEnergy b := by
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  refine le_antisymm ?_ ?_
  · -- `‖A† A‖₁ ≤ E_c(A†)^(1/2) E_b(A)^(1/2) = E_b(A)`.
    refine (nuclearENorm_comp_le (adjoint A) A b c).trans_eq ?_
    rw [hilbertSchmidtEnergy_adjoint A b c, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num)
      (by norm_num)]
    norm_num
  · -- For trace-class `A† A`, `E_b(A) = ∑ ‖A bᵢ‖² = re Tr (A† A) ≤ ‖Tr (A† A)‖ ≤ ‖A† A‖₁`.
    by_cases hA : adjoint A ∘L A ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule
    · have hsum := RCLike.hasSum_re _ (hasSum_inner_apply_trace b hA)
      simp only [hilbertSchmidtEnergy_def, ← ofReal_re_inner_adjoint_comp_self_apply]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i ↦ (isPositive_adjoint_comp_self A).re_inner_nonneg_right (b i)) hsum.summable,
        hsum.tsum_eq]
      exact (ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)).trans
        ((ofReal_norm _).trans_le (enorm_trace_le _))
    · rw [not_ne_iff.1 ((mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top _).not.1 hA)]
      exact le_top

end ContinuousLinearMap
