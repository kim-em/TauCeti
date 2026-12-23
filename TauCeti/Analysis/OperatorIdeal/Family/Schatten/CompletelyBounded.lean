/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.MapNorm
import TauCeti.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Amplifications and completely bounded maps on Schatten classes

For a finite index type $`\iota` and a Hilbert space $`E`, write $`E^{\iota}` for the Hilbert sum
{forward_lean}`PiLp 2 (fun _ : ι ↦ E)`. An operator $`A : E^{\iota} \to F^{\iota}` is an
$`\iota \times \iota` block matrix with blocks
$`A_{ij} = \operatorname{proj}_i \circ A \circ \operatorname{single}_j : E \to F`
({forward}`TauCeti.SchattenClass.block`), the matrix entries {name}`ContinuousLinearMap.piLpEntry`
of its underlying operator ({forward}`TauCeti.SchattenClass.toContinuousLinearMap_block`), and it is
determined by its blocks ({forward}`TauCeti.SchattenClass.ext_block`). The *amplification* of a
linear map $`T : S_p(E, F) \to S_q(E', F')` is the map
$`T^{(\iota)} : S_p(E^{\iota}, F^{\iota}) \to S_q(E'^{\iota}, F'^{\iota})` applying $`T` block by
block, $`[A_{ij}] \mapsto [T A_{ij}]` ({forward}`TauCeti.SchattenClass.amplify`,
{forward}`TauCeti.SchattenClass.block_amplify`). Amplification is linear in $`T` and functorial
({forward}`TauCeti.SchattenClass.amplify_comp`, {forward}`TauCeti.SchattenClass.amplify_id`), and it
sends the two-sided multiplication $`A \mapsto V A W` to the two-sided multiplication by the
block-diagonal operators $`V \oplus \cdots \oplus V` and $`W \oplus \cdots \oplus W`
({forward}`TauCeti.SchattenClass.amplify_compCompₗ`).

For a linear map $`T : S_2(E, F) \to S_2(E', F')` and $`1 \le p \le \infty`, the *completely bounded
$`S_p` norm* is

$`\|T\|_{cb,p} = \sup_m \|T^{(m)}\|_p \in [0, \infty]`

({forward}`TauCeti.schattenMapCbNorm`), the supremum over the amplifications indexed by
{forward_lean}`Fin m` of the $`S_p` norms {name}`TauCeti.schattenMapNorm`.

* The amplification to a one-point index type has the norm of $`T`
  ({forward}`TauCeti.schattenMapNorm_amplify_of_unique`), and
  $`\|T^{(\iota)}\|_p \le \|T^{(\kappa)}\|_p` whenever $`\iota` embeds in $`\kappa`, by compressing
  to a corner ({forward}`TauCeti.schattenMapNorm_amplify_le_of_embedding`). Hence
  $`m \mapsto \|T^{(m)}\|_p` is nondecreasing ({forward}`TauCeti.monotone_schattenMapNorm_amplify`),
  $`\|T\|_p \le \|T\|_{cb,p}` ({forward}`TauCeti.schattenMapNorm_le_schattenMapCbNorm`), and every
  finite index type gives $`\|T^{(\iota)}\|_p \le \|T\|_{cb,p}`
  ({forward}`TauCeti.schattenMapNorm_amplify_le_schattenMapCbNorm`).
* $`\|\cdot\|_{cb,p}` is a seminorm with values in $`[0, \infty]`
  ({forward}`TauCeti.schattenMapCbNorm_zero`, {forward}`TauCeti.schattenMapCbNorm_add_le`,
  {forward}`TauCeti.schattenMapCbNorm_smul`).
* Composition: $`\|S \circ T\|_{cb,p} \le \|S\|_{cb,p} \|T\|_{cb,p}`, read in $`[0, \infty]` with
  $`0 \cdot \infty = 0`, unless $`\|S\|_{cb,p} = 0` and $`\|T\|_{cb,p} = \infty`
  ({forward}`TauCeti.schattenMapCbNorm_comp_le`), and with no exception when $`S` is bounded on
  $`S_2` ({forward}`TauCeti.schattenMapCbNorm_coe_comp_le`).
* For bounded $`V` and $`W`, the two-sided multiplication $`A \mapsto V A W` has
  $`\|\cdot\|_{cb,p} \le \|V\| \|W\|` ({forward}`TauCeti.schattenMapCbNorm_compCompₗ_le`). For
  isometries $`U` and $`U'`, the map $`A \mapsto U A U'^{\dagger}` is a complete isometry: every
  amplification of it preserves every Schatten gauge
  ({forward}`TauCeti.schattenGauge_amplify_compCompₗ_adjoint`).
* The identity of a nonzero $`S_2(E, F)` has $`\|id\|_{cb,p} = 1`
  ({forward}`TauCeti.schattenMapCbNorm_id`).

## Implementation notes

The norms here are Schatten gauges of operators between Hilbert sums, as in the theory of Schur
multipliers on $`S_p`. They are not the C⋆-norms of
{name (scope := "Mathlib.Analysis.CStarAlgebra.CStarMatrix")}`CStarMatrix` used by
{name (scope := "TauCeti.Analysis.CStarAlgebra.CompletelyBounded.Basic")}`LinearMap.cbNorm` for maps
between C⋆-algebras; the two agree only at $`p = \infty`, after extending to the compact operators.

## References

* V. Lafforgue, M. de la Salle, *Non commutative Lp spaces without the completely bounded
  approximation property*, Duke Math. J. 160 (2011); arXiv 1004.2327v3, Section 1.1 and
  equation (2).
* G. Pisier, _Introduction to Operator Space Theory_, Cambridge University Press (2003), §1.1.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {E F E' F' E'' F'' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace SchattenClass

/-! ### Blocks and amplification -/

/-- The $`(i, j)` block $`\operatorname{proj}_i \circ A \circ \operatorname{single}_j : E \to F` of
an operator $`A : E^{\iota} \to F^{\iota}` between Hilbert sums, as a linear map between Schatten
classes. -/
def block (i j : ι) :
    SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F) →ₗ[𝕜]
      SchattenClass 𝕜 p E F :=
  compCompₗ (PiLp.proj 2 (fun _ : ι ↦ F) i) (PiLp.singleCLM 2 𝕜 (fun _ : ι ↦ E) j)

/-- The blocks of {lean}`A` are the matrix entries of its underlying operator. -/
@[simp]
theorem toContinuousLinearMap_block (i j : ι)
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    (block i j A).toContinuousLinearMap = A.toContinuousLinearMap.piLpEntry i j := by
  ext x
  simp [block]

/-- Two operators between Hilbert sums with the same blocks are equal. -/
theorem ext_block {A B : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)}
    (h : ∀ i j, block i j A = block i j B) : A = B :=
  OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    simpa using congrArg OperatorGauge.Carrier.toContinuousLinearMap (h i j)

/-- The block $`(k, l)` of the operator with the single block {lean}`X` at position $`(i, j)`. -/
@[simp]
theorem block_compCompₗ_singleCLM_proj (i j k l : ι) (X : SchattenClass 𝕜 p E F) :
    block k l (compCompₗ (PiLp.singleCLM 2 𝕜 (fun _ : ι ↦ F) i)
      (PiLp.proj 2 (fun _ : ι ↦ E) j) X) = if k = i ∧ l = j then X else 0 := by
  refine OperatorGauge.Carrier.ext ?_
  rw [toContinuousLinearMap_block, toContinuousLinearMap_compCompₗ,
    ← PiLp.singleEntryCLM_def, piLpEntry_singleEntryCLM]
  split_ifs <;> simp [OperatorGauge.Carrier.toContinuousLinearMap_zero]

variable (ι) in
/-- The *amplification* $`T^{(\iota)} : S_p(E^{\iota}, F^{\iota}) \to S_q(E'^{\iota}, F'^{\iota})`
of a linear map $`T : S_p(E, F) \to S_q(E', F')`, applying {lean}`T` to every block:
$`[A_{ij}] \mapsto [T A_{ij}]`. -/
def amplify (T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F') :
    SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F) →ₗ[𝕜]
      SchattenClass 𝕜 q (PiLp 2 fun _ : ι ↦ E') (PiLp 2 fun _ : ι ↦ F') :=
  ∑ i, ∑ j, compCompₗ (PiLp.singleCLM 2 𝕜 (fun _ : ι ↦ F') i)
    (PiLp.proj 2 (fun _ : ι ↦ E') j) ∘ₗ T ∘ₗ block i j

/-- *The defining property of the amplification.* The $`(i, j)` block of $`T^{(\iota)} A` is
$`T A_{ij}`. -/
@[simp]
theorem block_amplify (T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F')
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) (k l : ι) :
    block k l (amplify ι T A) = T (block k l A) := by
  simp_rw [amplify, LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
    block_compCompₗ_singleCLM_proj, ite_and]
  simp

@[simp]
theorem amplify_zero :
    amplify ι (0 : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F') = 0 :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ by simp

@[simp]
theorem amplify_add (S T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F') :
    amplify ι (S + T) = amplify ι S + amplify ι T :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ by simp

@[simp]
theorem amplify_smul (c : 𝕜) (T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F') :
    amplify ι (c • T) = c • amplify ι T :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ by simp

@[simp]
theorem amplify_id :
    amplify ι (LinearMap.id : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 p E F) =
      LinearMap.id :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ by simp

/-- *Functoriality.* $`(S \circ T)^{(\iota)} = S^{(\iota)} \circ T^{(\iota)}`. -/
theorem amplify_comp {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (S : SchattenClass 𝕜 q E' F' →ₗ[𝕜] SchattenClass 𝕜 r E'' F'')
    (T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F') :
    amplify ι (S ∘ₗ T) = amplify ι S ∘ₗ amplify ι T :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ by simp

/-- The amplification of the two-sided multiplication $`A \mapsto V A W` is the two-sided
multiplication by the block-diagonal operators $`V \oplus \cdots \oplus V` and
$`W \oplus \cdots \oplus W`. -/
theorem amplify_compCompₗ (V : F →L[𝕜] F') (W : E' →L[𝕜] E) :
    amplify ι (compCompₗ V W : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 p E' F') =
      compCompₗ (PiLp.piMap 2 fun _ : ι ↦ V) (PiLp.piMap 2 fun _ : ι ↦ W) :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ OperatorGauge.Carrier.ext <| by
    simp only [block_amplify, toContinuousLinearMap_compCompₗ, toContinuousLinearMap_block,
      piLpEntry_def, ← comp_assoc, PiLp.proj_comp_piMap]
    simp only [comp_assoc, PiLp.piMap_comp_singleCLM]

/-! ### Compressing an amplification to a corner -/

/-- Conjugating by the zero extension along an embedding $`f : \iota \hookrightarrow \kappa` places
the blocks of an operator at the positions {lean}`(f i, f j)`. -/
theorem block_compCompₗ_piLpExtendByZero (f : ι ↪ κ)
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) (i j : ι) :
    block (f i) (f j) (compCompₗ (LinearIsometry.piLpExtendByZero 2 𝕜 F f).toContinuousLinearMap
      ((LinearIsometry.piLpExtendByZero 2 𝕜 E f).toContinuousLinearMap†) A) = block i j A := by
  refine OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext fun x ↦ ?_
  have hx : ((LinearIsometry.piLpExtendByZero 2 𝕜 E f).toContinuousLinearMap†)
      (PiLp.single 2 (f j) x) = PiLp.single 2 j x := by
    ext k
    rw [LinearIsometry.adjoint_piLpExtendByZero_apply]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  simp only [toContinuousLinearMap_block, piLpEntry_def, toContinuousLinearMap_compCompₗ,
    comp_apply, PiLp.singleCLM_apply, PiLp.proj_apply, LinearIsometry.coe_toContinuousLinearMap,
    hx, LinearIsometry.piLpExtendByZero_apply_apply]

/-- Compressing by the zero extension along an embedding $`f : \iota \hookrightarrow \kappa` reads
off the blocks at the positions {lean}`(f i, f j)`. -/
theorem block_compCompₗ_adjoint_piLpExtendByZero (f : ι ↪ κ)
    (B : SchattenClass 𝕜 p (PiLp 2 fun _ : κ ↦ E) (PiLp 2 fun _ : κ ↦ F)) (i j : ι) :
    block i j (compCompₗ ((LinearIsometry.piLpExtendByZero 2 𝕜 F f).toContinuousLinearMap†)
      (LinearIsometry.piLpExtendByZero 2 𝕜 E f).toContinuousLinearMap B) =
      block (f i) (f j) B := by
  refine OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext fun x ↦ ?_
  simp

/-- *Corner compression.* For an embedding $`f : \iota \hookrightarrow \kappa` with zero extensions
$`U`, the amplification of {lean}`T` over {lean}`ι` is the compression
$`U^{\dagger} T^{(\kappa)}(U A U^{\dagger}) U` of the amplification over {lean}`κ`. -/
theorem amplify_apply_eq_compCompₗ_amplify (f : ι ↪ κ)
    (T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 q E' F')
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    amplify ι T A =
      compCompₗ ((LinearIsometry.piLpExtendByZero 2 𝕜 F' f).toContinuousLinearMap†)
        (LinearIsometry.piLpExtendByZero 2 𝕜 E' f).toContinuousLinearMap
        (amplify κ T
          (compCompₗ (LinearIsometry.piLpExtendByZero 2 𝕜 F f).toContinuousLinearMap
            ((LinearIsometry.piLpExtendByZero 2 𝕜 E f).toContinuousLinearMap†) A)) :=
  ext_block fun i j ↦ by
    rw [block_compCompₗ_adjoint_piLpExtendByZero, block_amplify, block_amplify,
      block_compCompₗ_piLpExtendByZero]

/-- Over a one-point index type, an operator is its single block, conjugated by the coordinate
isometry. -/
theorem eq_compCompₗ_block_of_unique [Unique ι]
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    A = compCompₗ (PiLp.singleLI 2 (fun _ : ι ↦ F) default).toContinuousLinearMap
      ((PiLp.singleLI 2 (fun _ : ι ↦ E) default).toContinuousLinearMap†)
      (block default default A) :=
  ext_block fun i j ↦ OperatorGauge.Carrier.ext <| by
    rw [Unique.eq_default i, Unique.eq_default j]
    ext x
    simp only [toContinuousLinearMap_block, toContinuousLinearMap_compCompₗ,
      PiLp.toContinuousLinearMap_singleLI, PiLp.adjoint_singleCLM]
    simp

end SchattenClass

open SchattenClass

/-! ### The $`S_p` norms of amplifications -/

variable (p) in
/-- The *completely bounded $`S_p` norm* $`\|T\|_{cb,p} \in [0, \infty]` of a linear map
$`T : S_2(E, F) \to S_2(E', F')`: the supremum over $`m` of the $`S_p` norms of the amplifications
$`T^{(m)} : S_2(E^m, F^m) \to S_2(E'^m, F'^m)`. The level $`m = 0` is the zero space and contributes
$`0`. -/
def schattenMapCbNorm (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') : ℝ≥0∞ :=
  ⨆ m : ℕ, schattenMapNorm p (amplify (Fin m) T)

/-- Over a one-point index type, an operator has the Schatten gauges of its single block. -/
theorem schattenGauge_block_default_of_unique [Unique ι]
    (A : SchattenClass 𝕜 q (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    schattenGauge p (block default default A).toContinuousLinearMap =
      schattenGauge p A.toContinuousLinearMap := by
  conv_rhs => rw [eq_compCompₗ_block_of_unique A]
  rw [toContinuousLinearMap_compCompₗ, schattenGauge_linearIsometry_comp_comp_adjoint]

/-- *Amplification to a one-point index type* does not change the $`S_p` norm. -/
theorem schattenMapNorm_amplify_of_unique [Unique ι]
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (amplify ι T) = schattenMapNorm p T := by
  refine le_antisymm (schattenMapNorm_le fun A hA ↦ ?_) (schattenMapNorm_le fun B hB ↦ ?_)
  · rw [← schattenGauge_block_default_of_unique, block_amplify]
    exact schattenGauge_apply_le_schattenMapNorm T
      ((schattenGauge_block_default_of_unique A).trans_le hA)
  · set A : SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F) :=
      compCompₗ (PiLp.singleLI 2 (fun _ : ι ↦ F) default).toContinuousLinearMap
        ((PiLp.singleLI 2 (fun _ : ι ↦ E) default).toContinuousLinearMap†) B
    have hblock : block default default A = B :=
      OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext fun x ↦ by simp [A]
    have hA : schattenGauge p A.toContinuousLinearMap ≤ 1 := by
      rwa [← schattenGauge_block_default_of_unique, hblock]
    have h := schattenGauge_apply_le_schattenMapNorm (amplify ι T) hA
    rwa [← schattenGauge_block_default_of_unique, block_amplify, hblock] at h

/-- *Monotonicity in the index type.* If {lean}`ι` embeds in {lean}`κ`, then
$`\|T^{(\iota)}\|_p \le \|T^{(\kappa)}\|_p`: compress to a corner. -/
theorem schattenMapNorm_amplify_le_of_embedding (f : ι ↪ κ)
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (amplify ι T) ≤ schattenMapNorm p (amplify κ T) := by
  refine schattenMapNorm_le fun A hA ↦ ?_
  rw [amplify_apply_eq_compCompₗ_amplify f, toContinuousLinearMap_compCompₗ]
  refine (schattenGauge_comp_comp_le_of_norm_le_one p
    (LinearIsometry.piLpExtendByZero 2 𝕜 F' f).norm_adjoint_toContinuousLinearMap_le
    (LinearIsometry.piLpExtendByZero 2 𝕜 E' f).norm_toContinuousLinearMap_le _).trans ?_
  refine schattenGauge_apply_le_schattenMapNorm _ ?_
  rwa [toContinuousLinearMap_compCompₗ, schattenGauge_linearIsometry_comp_comp_adjoint]

/-- The $`S_p` norms $`\|T^{(m)}\|_p` of the amplifications are nondecreasing in $`m`. -/
theorem monotone_schattenMapNorm_amplify
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    Monotone fun m : ℕ ↦ schattenMapNorm p (amplify (Fin m) T) :=
  fun _ _ hmn ↦ schattenMapNorm_amplify_le_of_embedding (Fin.castLEEmb hmn) T

/-! ### The completely bounded norm -/

/-- Every amplification over a finite index type has $`\|T^{(\iota)}\|_p \le \|T\|_{cb,p}`. -/
theorem schattenMapNorm_amplify_le_schattenMapCbNorm
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (amplify ι T) ≤ schattenMapCbNorm p T :=
  (schattenMapNorm_amplify_le_of_embedding (Fintype.equivFin ι).toEmbedding T).trans <|
    le_iSup (fun m : ℕ ↦ schattenMapNorm p (amplify (Fin m) T)) (Fintype.card ι)

/-- $`\|T\|_{cb,p} \le c` exactly when every amplification $`T^{(m)}` has $`\|T^{(m)}\|_p \le c`. -/
theorem schattenMapCbNorm_le_iff {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'}
    {c : ℝ≥0∞} :
    schattenMapCbNorm p T ≤ c ↔ ∀ m : ℕ, schattenMapNorm p (amplify (Fin m) T) ≤ c :=
  iSup_le_iff

/-- *The defining bound.* $`\|T^{(\iota)} A\|_p \le \|T\|_{cb,p} \|A\|_p` for every finite index
type {lean}`ι` and every {lean}`A` of finite {lean}`p`-gauge. -/
theorem schattenGauge_amplify_apply_le_schattenMapCbNorm_mul
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    {A : SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)}
    (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p (amplify ι T A).toContinuousLinearMap ≤
      schattenMapCbNorm p T * schattenGauge p A.toContinuousLinearMap :=
  (schattenGauge_apply_le_schattenMapNorm_mul _ hA).trans <| by
    gcongr
    exact schattenMapNorm_amplify_le_schattenMapCbNorm T

/-- $`\|T\|_p \le \|T\|_{cb,p}`. -/
theorem schattenMapNorm_le_schattenMapCbNorm
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p T ≤ schattenMapCbNorm p T :=
  (schattenMapNorm_amplify_of_unique (ι := Fin 1) T).symm.trans_le
    (schattenMapNorm_amplify_le_schattenMapCbNorm T)

@[simp]
theorem schattenMapCbNorm_zero :
    schattenMapCbNorm p (0 : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') = 0 := by
  simp [schattenMapCbNorm]

/-- $`\|S + T\|_{cb,p} \le \|S\|_{cb,p} + \|T\|_{cb,p}`. -/
theorem schattenMapCbNorm_add_le (S T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapCbNorm p (S + T) ≤ schattenMapCbNorm p S + schattenMapCbNorm p T :=
  schattenMapCbNorm_le_iff.2 fun m ↦ by
    rw [amplify_add]
    exact (schattenMapNorm_add_le _ _).trans (add_le_add
      (schattenMapNorm_amplify_le_schattenMapCbNorm S)
      (schattenMapNorm_amplify_le_schattenMapCbNorm T))

/-- $`\|c T\|_{cb,p} = |c| \|T\|_{cb,p}`. -/
theorem schattenMapCbNorm_smul (c : 𝕜)
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapCbNorm p (c • T) = ‖c‖ₑ * schattenMapCbNorm p T := by
  simp only [schattenMapCbNorm, amplify_smul, schattenMapNorm_smul, ENNReal.mul_iSup]

/-- *Composition.* $`\|S \circ T\|_{cb,p} \le \|S\|_{cb,p} \|T\|_{cb,p}` in $`[0, \infty]`, unless
$`\|S\|_{cb,p} = 0` and $`\|T\|_{cb,p} = \infty`. -/
theorem schattenMapCbNorm_comp_le
    (S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'')
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    (h : schattenMapCbNorm p S ≠ 0 ∨ schattenMapCbNorm p T ≠ ∞) :
    schattenMapCbNorm p (S ∘ₗ T) ≤ schattenMapCbNorm p S * schattenMapCbNorm p T := by
  by_cases hT : schattenMapCbNorm p T = ∞
  · rw [hT, ENNReal.mul_top (h.resolve_right (not_not.2 hT))]
    exact le_top
  refine schattenMapCbNorm_le_iff.2 fun m ↦ ?_
  have hTm := schattenMapNorm_amplify_le_schattenMapCbNorm (p := p) (ι := Fin m) T
  rw [amplify_comp]
  exact (schattenMapNorm_comp_le _ _ (.inr (ne_top_of_le_ne_top hT hTm))).trans
    (mul_le_mul' (schattenMapNorm_amplify_le_schattenMapCbNorm S) hTm)

/-- *Composition with a bounded map.* If {lean}`S` is bounded on $`S_2`, then
$`\|S \circ T\|_{cb,p} \le \|S\|_{cb,p} \|T\|_{cb,p}` in $`[0, \infty]` with no exception. -/
theorem schattenMapCbNorm_coe_comp_le
    (S : SchattenClass 𝕜 2 E' F' →L[𝕜] SchattenClass 𝕜 2 E'' F'')
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapCbNorm p ((S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'') ∘ₗ T) ≤
      schattenMapCbNorm p (S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'') *
        schattenMapCbNorm p T := by
  by_cases hS :
      schattenMapCbNorm p (S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'') = 0
  · have hS' : S = 0 := eq_zero_of_schattenMapNorm_eq_zero (p := p) <|
      nonpos_iff_eq_zero.1 <| hS ▸ schattenMapNorm_le_schattenMapCbNorm _
    rw [hS', ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp, schattenMapCbNorm_zero]
    exact zero_le
  · exact schattenMapCbNorm_comp_le _ _ (.inl hS)

/-- On the zero space every map has $`\|T\|_{cb,p} = 0`. -/
theorem schattenMapCbNorm_of_subsingleton [Subsingleton (SchattenClass 𝕜 2 E F)]
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapCbNorm p T = 0 := by
  rw [Subsingleton.elim T 0, schattenMapCbNorm_zero]

/-! ### Two-sided multiplications -/

/-- Every amplification of the two-sided multiplication $`A \mapsto V A W` satisfies
$`\|(V \cdot W)^{(\iota)} A\|_p \le \|V\| \|A\|_p \|W\|`. -/
theorem schattenGauge_amplify_compCompₗ_le (V : F →L[𝕜] F') (W : E' →L[𝕜] E)
    (A : SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    schattenGauge p (amplify ι (compCompₗ V W) A).toContinuousLinearMap ≤
      ‖V‖ₑ * schattenGauge p A.toContinuousLinearMap * ‖W‖ₑ := by
  rw [amplify_compCompₗ, toContinuousLinearMap_compCompₗ]
  refine (schattenGauge_comp_comp_le p _ _ _).trans ?_
  gcongr
  · exact eNorm_le_iff_norm_le.2 (PiLp.norm_piMap_le (norm_nonneg V) fun _ ↦ le_rfl)
  · exact eNorm_le_iff_norm_le.2 (PiLp.norm_piMap_le (norm_nonneg W) fun _ ↦ le_rfl)

/-- Every amplification of a two-sided multiplication $`A \mapsto V A W` by contractions does not
increase the Schatten gauges. -/
theorem schattenGauge_amplify_compCompₗ_le_of_norm_le_one {V : F →L[𝕜] F'} {W : E' →L[𝕜] E}
    (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (A : SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    schattenGauge p (amplify ι (compCompₗ V W) A).toContinuousLinearMap ≤
      schattenGauge p A.toContinuousLinearMap := by
  rw [amplify_compCompₗ, toContinuousLinearMap_compCompₗ]
  refine schattenGauge_comp_comp_le_of_norm_le_one p ?_ ?_ _
  · exact PiLp.norm_piMap_le zero_le_one fun _ ↦ hV
  · exact PiLp.norm_piMap_le zero_le_one fun _ ↦ hW

/-- *Two-sided multiplication.* $`A \mapsto V A W` has $`\|\cdot\|_{cb,p} \le \|V\| \|W\|`. -/
theorem schattenMapCbNorm_compCompₗ_le (V : F →L[𝕜] F') (W : E' →L[𝕜] E) :
    schattenMapCbNorm p (compCompₗ V W) ≤ ‖V‖ₑ * ‖W‖ₑ :=
  schattenMapCbNorm_le_iff.2 fun _ ↦ schattenMapNorm_le fun A hA ↦
    (schattenGauge_amplify_compCompₗ_le V W A).trans <| by
      calc ‖V‖ₑ * schattenGauge p A.toContinuousLinearMap * ‖W‖ₑ ≤ ‖V‖ₑ * 1 * ‖W‖ₑ := by gcongr
        _ = _ := by rw [mul_one]

/-- *Isometric conjugations are complete isometries.* For isometries $`U : F \to F'` and
$`U' : E \to E'`, every amplification of $`A \mapsto U A U'^{\dagger}` preserves every Schatten
gauge. -/
theorem schattenGauge_amplify_compCompₗ_adjoint (U : F →ₗᵢ[𝕜] F') (U' : E →ₗᵢ[𝕜] E')
    (A : SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F)) :
    schattenGauge p (amplify ι (compCompₗ U.toContinuousLinearMap
      (U'.toContinuousLinearMap†)) A).toContinuousLinearMap =
      schattenGauge p A.toContinuousLinearMap := by
  refine le_antisymm (schattenGauge_amplify_compCompₗ_le_of_norm_le_one
    U.norm_toContinuousLinearMap_le U'.norm_adjoint_toContinuousLinearMap_le A) ?_
  have hinv : (compCompₗ (U.toContinuousLinearMap†) U'.toContinuousLinearMap ∘ₗ
      compCompₗ U.toContinuousLinearMap (U'.toContinuousLinearMap†) :
        SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) = LinearMap.id :=
    LinearMap.ext fun B ↦ compCompₗ_adjoint_compCompₗ U U' B
  calc schattenGauge p A.toContinuousLinearMap
      = schattenGauge p (amplify ι (compCompₗ (U.toContinuousLinearMap†)
          U'.toContinuousLinearMap) (amplify ι (compCompₗ U.toContinuousLinearMap
            (U'.toContinuousLinearMap†)) A)).toContinuousLinearMap := by
        rw [← LinearMap.comp_apply, ← amplify_comp, hinv, amplify_id, LinearMap.id_apply]
    _ ≤ _ := schattenGauge_amplify_compCompₗ_le_of_norm_le_one
        U.norm_adjoint_toContinuousLinearMap_le U'.norm_toContinuousLinearMap_le _

/-- The identity has $`\|id\|_{cb,p} \le 1`. -/
theorem schattenMapCbNorm_id_le :
    schattenMapCbNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) ≤ 1 :=
  schattenMapCbNorm_le_iff.2 fun _ ↦ by
    rw [amplify_id]
    exact schattenMapNorm_id_le

/-- *The identity of a nonzero $`S_2`* has $`\|id\|_{cb,p} = 1`. -/
@[simp]
theorem schattenMapCbNorm_id [Nontrivial E] [Nontrivial F] :
    schattenMapCbNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) =
      1 :=
  le_antisymm schattenMapCbNorm_id_le <|
    (schattenMapNorm_id (p := p)).symm.trans_le (schattenMapNorm_le_schattenMapCbNorm _)

end TauCeti
