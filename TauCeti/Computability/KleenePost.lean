/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.RecursiveIn
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kleene–Post theorem

Kleene and Post proved that there exist Turing incomparable sets strictly between the computable
degree $`0` and its jump $`0'`. Unlike the c.e. Friedberg–Muchnik construction, which must enumerate
into finite stages and repair injuries when oracle computations change, the Kleene–Post construction
uses {lean}`(∅ : Set ℕ).jump` directly as an oracle to settle one diagonal requirement per stage
without injury.

At stage $`s`, the state is a pair $`(\alpha_s, \beta_s)` (an element of
{lean}`List Bool × List Bool`) of finite binary initial segments of two sets
$`A, B \subseteq \mathbb{N}`. Even stage $`s = 2 \cdot e` satisfies
$`A \ne \Phi_e^B` at the fresh witness coordinate $`x = \operatorname{length}(\alpha_s)`:

1. Using the jump {lean}`(∅ : Set ℕ).jump`, decide the c.e. search
   $`\operatorname{findConvergentExt}(\operatorname{ofNat}(\operatorname{Code}, e), x, \beta_s)` for
   a finite binary suffix $`\delta` on which bounded evaluation halts.
2. Under the extension-or-permanent-divergence alternative
   ({name (full := TauCeti.Oracle.Single.Code.exists_prefix_mem_eval_or_forall_eval_eq_none)}`Code.exists_prefix_mem_eval_or_forall_eval_eq_none`),
   if a halting suffix $`(\delta, d)` is found, extend $`\alpha_s` by
   $`[\operatorname{decide}(\operatorname{output}(d) = 0)]` and $`\beta_s` by
   {forward_lean}`δ ++ [false]`; then every set $`Y` extending $`\beta_{s+1}` satisfies
   $`\operatorname{output}(d) \in \Phi_e^Y(x)` while every set $`X` extending $`\alpha_{s+1}`
   disagrees with {name}`TauCeti.Oracle.Single.Code.Halt.output` of $`d` at $`x`. If no halting
   suffix exists, $`\Phi_e^Y(x)` diverges ({name}`Part.none`) on every set $`Y` extending
   $`\beta_s`, and extending both strings by {lean}`[false]` preserves that permanent divergence
   while advancing both lengths.

Odd stage $`s = 2 \cdot e + 1` applies the symmetric step to satisfy $`B \ne \Phi_e^A`. Because both
stage strings strictly lengthen at every step, every coordinate is covered, the partial stage-union
oracles {forward_lean (ns := TauCeti.KleenePost)}`bitChainOracle stageA` and
{forward_lean (ns := TauCeti.KleenePost)}`bitChainOracle stageB` have total domain {name}`Set.univ`
and coincide with {forward_lean (ns := TauCeti.KleenePost)}`kleenePostSetA.oracle` and
{forward_lean (ns := TauCeti.KleenePost)}`kleenePostSetB.oracle`, and {lean}`(∅ : Set ℕ).jump`
computes both limit sets. Unlike the Friedberg–Muchnik theorem, this oracle-assisted construction
only establishes Turing reducibility to {lean}`(∅ : Set ℕ).jump` rather than c.e. membership.

The final section characterizes both satisfaction regimes (convergent disagreement and permanent
divergence) on {forward (full := TauCeti.kleenePostSetA)}`kleenePostSetA` and
{forward (full := TauCeti.kleenePostSetB)}`kleenePostSetB`.

## Main definitions

* {forward}`TauCeti.KleenePost.diagStep`: one diagonal forcing step extending $`(\alpha, \beta)`
  against a program $`c` at witness $`\operatorname{length}(\alpha)`.
* {forward}`TauCeti.KleenePost.stageStep`, {forward}`TauCeti.KleenePost.stage`,
  {forward}`TauCeti.KleenePost.stageA`, {forward}`TauCeti.KleenePost.stageB`: the
  $`\emptyset'`-computable sequence of finite binary initial segments.
* {forward}`TauCeti.kleenePostSetA`, {forward}`TauCeti.kleenePostSetB`: the two limit sets below
  {lean}`(∅ : Set ℕ).jump`.

## Main results

* {forward}`TauCeti.KleenePost.computableIn_jump_diagStep`,
  {forward}`TauCeti.KleenePost.computableIn_jump_stage`: every jump {lean}`fun Z : Set ℕ => Z.jump`
  computes the diagonal step and stage sequence.
* {forward}`TauCeti.KleenePost.exists_mem_eval_and_oracle_ne_of_hasConvergentExt`,
  {forward}`TauCeti.KleenePost.eval_eq_none_and_notMem_of_not_hasConvergentExt`,
  {forward}`TauCeti.KleenePost.eval_ne_oracle_of_extendsBits_diagStep`: diagonal forcing in the
  convergent and permanently divergent regimes, and the combined disagreement theorem.
* {forward}`TauCeti.dom_bitChainOracle_stageA_eq_univ`,
  {forward}`TauCeti.dom_bitChainOracle_stageB_eq_univ`,
  {forward}`TauCeti.bitChainOracle_stageA_eq_oracle`,
  {forward}`TauCeti.bitChainOracle_stageB_eq_oracle`: totality and coherence of the partial
  stage-union oracles.
* {forward}`TauCeti.turingReducible_kleenePostSetA_jump_empty`,
  {forward}`TauCeti.turingReducible_kleenePostSetB_jump_empty`,
  {forward}`TauCeti.not_turingReducible_kleenePostSetA_kleenePostSetB`,
  {forward}`TauCeti.not_turingReducible_kleenePostSetB_kleenePostSetA`: both sets reduce to
  {lean}`(∅ : Set ℕ).jump` and are Turing incomparable.
* {forward}`TauCeti.kleene_post`, {forward}`TauCeti.exists_incomparable_turingDegrees_mem_Ioo`: the
  Kleene–Post theorem in set and Turing-degree forms.

## References

* S. C. Kleene and E. L. Post, _The upper semi-lattice of degrees of recursive unsolvability_,
  Ann. of Math. (2) *59* (1954), 379–407.
* R. I. Soare, _Recursively Enumerable Sets and Degrees_, Springer, 1987, Theorem VI.1.2,
  pp. 95–97.
-/

public section

open Denumerable Encodable Primrec TauCeti.Oracle.Single

namespace TauCeti

namespace KleenePost

/-! ### One diagonal forcing step -/

open Classical in
/-- *One diagonal forcing step* against program {lean}`c` at witness coordinate {lean}`α.length`:
* if {lean}`Code.findConvergentExt c α.length β` finds $`(\delta, d)` making {lean}`c` halt at
  {lean}`α.length` over $`\beta ++ \delta`, extend {lean}`α` by
  $`[\operatorname{decide}(\operatorname{output}(d) = 0)]` (forcing
  $`\operatorname{oracle}(X)(\operatorname{length}(\alpha)) \ne \operatorname{output}(d)`) and
  extend {lean}`β` by {forward_lean}`δ ++ [false]` (preserving the convergent run while lengthening
  {lean}`β`);
* if no convergent extension exists, extend both {lean}`α` and {lean}`β` by {lean}`[false]`. -/
noncomputable def diagStep (c : Code) (α β : List Bool) : List Bool × List Bool :=
  match (Code.findConvergentExt c α.length β).toOption with
  | some (δ, d) => (α ++ [decide (d.output = 0)], β ++ δ ++ [false])
  | none => (α ++ [false], β ++ [false])

/-- In the convergent regime, {name}`diagStep` sets the bit at {lean}`α.length` to
{lean}`decide (d.output = 0)` (forcing $`\operatorname{oracle}(X)(\operatorname{length}(\alpha))` to
disagree with {lean}`d.output`) and commits {lean}`δ` followed by {name}`false` on the monitored
side. -/
theorem diagStep_of_mem_findConvergentExt {c : Code} {α β δ : List Bool} {d : Code.Halt}
    (h : (δ, d) ∈ Code.findConvergentExt c α.length β) :
    diagStep c α β = (α ++ [decide (d.output = 0)], β ++ δ ++ [false]) := by
  classical
  have hopt : (Code.findConvergentExt c α.length β).toOption = some (δ, d) :=
    Part.toOption_eq_some_iff.2 h
  simp [diagStep, hopt]

/-- In the permanently divergent regime, {name}`diagStep` extends both strings by {lean}`[false]`.
-/
theorem diagStep_of_not_hasConvergentExt {c : Code} {α β : List Bool}
    (h : ¬Code.HasConvergentExt c α.length β) :
    diagStep c α β = (α ++ [false], β ++ [false]) := by
  classical
  have hopt : (Code.findConvergentExt c α.length β).toOption = none :=
    Part.toOption_eq_none_iff.2 (mt Code.dom_findConvergentExt_iff.1 h)
  simp [diagStep, hopt]

/-- The first output of {lean}`diagStep c α β` extends {lean}`α` as a prefix. -/
theorem prefix_fst_diagStep (c : Code) (α β : List Bool) : α <+: (diagStep c α β).1 := by
  classical
  unfold diagStep
  split <;> exact List.prefix_append _ _

/-- {lean}`diagStep c α β` extends {lean}`α` by exactly one bit. -/
@[simp]
theorem length_fst_diagStep (c : Code) (α β : List Bool) :
    (diagStep c α β).1.length = α.length + 1 := by
  classical
  unfold diagStep
  split <;> simp

/-- {lean}`diagStep c α β` strictly increases the length of its first string. -/
theorem length_lt_fst_diagStep (c : Code) (α β : List Bool) :
    α.length < (diagStep c α β).1.length := by
  simp

/-- The second output of {lean}`diagStep c α β` extends {lean}`β` as a prefix. -/
theorem prefix_snd_diagStep (c : Code) (α β : List Bool) : β <+: (diagStep c α β).2 := by
  classical
  unfold diagStep
  split
  · rw [List.append_assoc]
    exact List.prefix_append _ _
  · exact List.prefix_append _ _

/-- {lean}`diagStep c α β` strictly increases the length of its second string. -/
theorem length_lt_snd_diagStep (c : Code) (α β : List Bool) :
    β.length < (diagStep c α β).2.length := by
  classical
  unfold diagStep
  split <;> simp

/-- *Convergent disagreement.* When {lean}`Code.HasConvergentExt c α.length β` holds,
{lean}`diagStep c α β` forces a single convergent value $`y` of
$`\operatorname{eval}(\operatorname{oracle}(Y), c, \operatorname{length}(\alpha))` for every $`Y`
extending the second string while forcing
$`\operatorname{oracle}(X)(\operatorname{length}(\alpha)) \ne \operatorname{some}(y)` for every $`X`
extending the first. -/
theorem exists_mem_eval_and_oracle_ne_of_hasConvergentExt {c : Code} {α β : List Bool}
    (h : Code.HasConvergentExt c α.length β) :
    ∃ y : ℕ, ∀ ⦃X Y : Set ℕ⦄,
      X.ExtendsBits (diagStep c α β).1 → Y.ExtendsBits (diagStep c α β).2 →
        y ∈ Code.eval Y.oracle c α.length ∧ X.oracle α.length ≠ Part.some y := by
  obtain ⟨⟨δ, d⟩, hmem⟩ := Part.dom_iff_mem.1 (Code.dom_findConvergentExt_iff.2 h)
  have hstep := diagStep_of_mem_findConvergentExt hmem
  refine ⟨d.output, fun X Y hX hY => ?_⟩
  rw [hstep] at hX hY
  have hYδ : Y.ExtendsBits (β ++ δ) := hY.of_prefix (List.prefix_append _ _)
  have heval : d.output ∈ Code.eval Y.oracle c α.length :=
    Code.mem_eval_oracle_of_mem_findConvergentExt hmem hYδ
  have hget : (α ++ [decide (d.output = 0)])[α.length]? = some (decide (d.output = 0)) := by simp
  have horacle : X.oracle α.length = Part.some (decide (d.output = 0)).toNat :=
    hX.oracle_eq_some_toNat hget
  refine ⟨heval, ?_⟩
  rw [horacle, ne_eq, Part.some_inj]
  by_cases h0 : d.output = 0 <;> simp [h0, Ne.symm]

/-- *Permanent divergence.* When {lean}`¬Code.HasConvergentExt c α.length β`,
{lean}`Code.eval Y.oracle c α.length = Part.none` for every set {lean}`Y` extending {lean}`β`, while
every set {lean}`X` extending {lean}`(diagStep c α β).1` satisfies {lean}`α.length ∉ X` and
{lean}`X.oracle α.length = Part.some 0`. -/
theorem eval_eq_none_and_notMem_of_not_hasConvergentExt {c : Code} {α β : List Bool}
    (h : ¬Code.HasConvergentExt c α.length β) {X Y : Set ℕ}
    (hX : X.ExtendsBits (diagStep c α β).1) (hY : Y.ExtendsBits β) :
    Code.eval Y.oracle c α.length = Part.none ∧ α.length ∉ X ∧
      X.oracle α.length = Part.some 0 := by
  rw [diagStep_of_not_hasConvergentExt h] at hX
  have hxnot : α.length ∉ X := by simpa using (Set.extendsBits_concat.1 hX).2
  exact ⟨Code.not_hasConvergentExt_iff.1 h Y hY, hxnot, by simp [hxnot]⟩

/-- *Diagonal forcing theorem.* For every program {lean}`c`, pair $`(\alpha, \beta)`, and sets
$`X, Y` extending the two outputs of {lean}`diagStep c α β`,
{lean}`Code.eval Y.oracle c α.length ≠ X.oracle α.length`. -/
theorem eval_ne_oracle_of_extendsBits_diagStep {c : Code} {α β : List Bool} {X Y : Set ℕ}
    (hX : X.ExtendsBits (diagStep c α β).1) (hY : Y.ExtendsBits (diagStep c α β).2) :
    Code.eval Y.oracle c α.length ≠ X.oracle α.length := by
  by_cases h : Code.HasConvergentExt c α.length β
  · obtain ⟨y, hy⟩ := exists_mem_eval_and_oracle_ne_of_hasConvergentExt h
    obtain ⟨heval, hne⟩ := hy hX hY
    rw [Part.eq_some_iff.2 heval]
    exact hne.symm
  · rw [(eval_eq_none_and_notMem_of_not_hasConvergentExt h hX
      (hY.of_prefix (prefix_snd_diagStep c α β))).1]
    simp

/-- Every jump {lean}`Z.jump` computes {name}`diagStep` uniformly in $`(c, \alpha, \beta)`. -/
theorem computableIn_jump_diagStep (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle}
      fun p : Code × List Bool × List Bool => diagStep p.1 p.2.1 p.2.2 := by
  classical
  have hq : Primrec fun p : Code × List Bool × List Bool => (p.1, p.2.1.length, p.2.2) :=
    fst.pair ((list_length.comp (fst.comp snd)).pair (snd.comp snd))
  have hfind : ComputableIn {Z.jump.oracle}
      fun p : Code × List Bool × List Bool =>
        (Code.findConvergentExt p.1 p.2.1.length p.2.2).toOption :=
    (Code.partrec_findConvergentExt.computableIn_jump_toOption Z).comp hq.computableIn
  have hnone : Primrec fun r : (Code × List Bool × List Bool) × Option (List Bool × Code.Halt) =>
      (r.1.2.1 ++ [false], r.1.2.2 ++ [false]) :=
    (list_concat.comp (fst.comp (snd.comp fst)) (const false)).pair
      (list_concat.comp (snd.comp (snd.comp fst)) (const false))
  have hbit : Primrec
      fun u : ((Code × List Bool × List Bool) × Option (List Bool × Code.Halt)) ×
          (List Bool × Code.Halt) =>
        decide (u.2.2.output = 0) :=
    (Primrec.beq.comp (Code.Halt.primrec_output.comp (snd.comp snd)) (const 0)).of_eq
      fun _ => Bool.eq_iff_iff.2 (beq_iff_eq.trans decide_eq_true_iff.symm)
  have hsome : Primrec₂
      fun (r : (Code × List Bool × List Bool) × Option (List Bool × Code.Halt))
          (w : List Bool × Code.Halt) =>
        (r.1.2.1 ++ [decide (w.2.output = 0)], r.1.2.2 ++ w.1 ++ [false]) :=
    ((list_concat.comp (fst.comp (snd.comp (fst.comp fst))) hbit).pair
      (list_concat.comp
        (list_append.comp (snd.comp (snd.comp (fst.comp fst))) (fst.comp snd))
        (const false))).to₂
  have hpost := option_casesOn snd hnone hsome
  refine RecursiveIn.of_eq (hpost.computableIn.comp (ComputableIn.id.pair hfind)) fun p => ?_
  congr 1
  dsimp only [id_eq]
  unfold diagStep
  rcases (Code.findConvergentExt p.1 p.2.1.length p.2.2).toOption with _ | ⟨δ, d⟩ <;> rfl

/-! ### Stage recursion, coherence, and coordinate coverage -/

/-- One stage transition of the Kleene–Post construction: even {lean}`s` runs {name}`diagStep` on
{lean}`(st.1, st.2)` and odd {lean}`s` runs {name}`diagStep` on {lean}`(st.2, st.1)` and swaps the
output pair. -/
noncomputable def stageStep (s : ℕ) (st : List Bool × List Bool) : List Bool × List Bool :=
  bif s.bodd then
    (diagStep (ofNat Code s.div2) st.2 st.1).swap
  else
    diagStep (ofNat Code s.div2) st.1 st.2

/-- Unfolding {name}`stageStep`. -/
theorem stageStep_def (s : ℕ) (st : List Bool × List Bool) :
    stageStep s st =
      bif s.bodd then
        (diagStep (ofNat Code s.div2) st.2 st.1).swap
      else
        diagStep (ofNat Code s.div2) st.1 st.2 :=
  (rfl)

/-- At stage $`0`, {name}`stageStep` runs {name}`diagStep` for {lean}`ofNat Code 0` on
{lean}`(st.1, st.2)`. -/
@[simp]
theorem stageStep_zero (st : List Bool × List Bool) :
    stageStep 0 st = diagStep (ofNat Code 0) st.1 st.2 :=
  (rfl)

/-- At an even stage $`2 \cdot e`, {name}`stageStep` runs {name}`diagStep` for {lean}`ofNat Code e`
on {lean}`(st.1, st.2)`. -/
@[simp]
theorem stageStep_two_mul (e : ℕ) (st : List Bool × List Bool) :
    stageStep (2 * e) st = diagStep (ofNat Code e) st.1 st.2 := by
  simp [stageStep, Nat.bodd_mul, Nat.div2_val]

/-- At an odd stage $`2 \cdot e + 1`, {name}`stageStep` runs {name}`diagStep` for
{lean}`ofNat Code e` on {lean}`(st.2, st.1)` and swaps the output pair. -/
@[simp]
theorem stageStep_two_mul_add_one (e : ℕ) (st : List Bool × List Bool) :
    stageStep (2 * e + 1) st = (diagStep (ofNat Code e) st.2 st.1).swap := by
  simp [stageStep, Nat.bodd_mul, Nat.div2_val]

/-- *Stage recursion of the Kleene–Post construction.* Stage $`0` begins at {lean}`([], [])`; even
stage $`2 \cdot e` diagonalizes $`A` against {forward_lean}`ofNat Code e` relative to $`B`, and odd
stage $`2 \cdot e + 1` swaps the sides to diagonalize $`B` against {forward_lean}`ofNat Code e`
relative to $`A`. -/
noncomputable def stage : ℕ → List Bool × List Bool
  | 0 => ([], [])
  | s + 1 => stageStep s (stage s)

/-- Stage $`0` consists of two empty binary strings. -/
@[simp]
theorem stage_zero : stage 0 = ([], []) :=
  (rfl)

/-- Stage $`s + 1` applies {lean}`stageStep s` to {lean}`stage s`. -/
theorem stage_succ (s : ℕ) : stage (s + 1) = stageStep s (stage s) :=
  (rfl)

/-- The binary initial segment of {forward}`kleenePostSetA` at stage {lean}`s`. -/
noncomputable def stageA (s : ℕ) : List Bool :=
  (stage s).1

/-- The binary initial segment of {forward}`kleenePostSetB` at stage {lean}`s`. -/
noncomputable def stageB (s : ℕ) : List Bool :=
  (stage s).2

/-- Unfolding {name}`stageA`. -/
theorem stageA_def (s : ℕ) : stageA s = (stage s).1 :=
  (rfl)

/-- Unfolding {name}`stageB`. -/
theorem stageB_def (s : ℕ) : stageB s = (stage s).2 :=
  (rfl)

/-- The first component of {lean}`stage s` is {lean}`stageA s`. -/
@[simp]
theorem fst_stage (s : ℕ) : (stage s).1 = stageA s :=
  (rfl)

/-- The second component of {lean}`stage s` is {lean}`stageB s`. -/
@[simp]
theorem snd_stage (s : ℕ) : (stage s).2 = stageB s :=
  (rfl)

/-- {lean}`stage s` pairs {lean}`stageA s` and {lean}`stageB s`. -/
theorem stage_eq_pair (s : ℕ) : stage s = (stageA s, stageB s) :=
  (rfl)

/-- {name}`stageA` starts at the empty binary string. -/
@[simp]
theorem stageA_zero : stageA 0 = [] :=
  (rfl)

/-- {name}`stageB` starts at the empty binary string. -/
@[simp]
theorem stageB_zero : stageB 0 = [] :=
  (rfl)

/-- Even stage transition $`2 \cdot e \to 2 \cdot e + 1`: {name}`diagStep` acts directly on
{lean}`stageA (2 * e)` against {lean}`stageB (2 * e)`. -/
theorem stage_two_mul_succ (e : ℕ) :
    stage (2 * e + 1) = diagStep (ofNat Code e) (stageA (2 * e)) (stageB (2 * e)) := by
  rw [stage_succ, stageStep_two_mul, fst_stage, snd_stage]

/-- Odd stage transition $`2 \cdot e + 1 \to 2 \cdot e + 2`: {name}`diagStep` acts on
{lean}`stageB (2 * e + 1)` against {lean}`stageA (2 * e + 1)` and swaps the resulting pair. -/
theorem stage_two_mul_add_one_succ (e : ℕ) :
    stage (2 * e + 1 + 1) =
      (diagStep (ofNat Code e) (stageB (2 * e + 1)) (stageA (2 * e + 1))).swap := by
  rw [stage_succ, stageStep_two_mul_add_one, fst_stage, snd_stage]

/-- Even stage transition for {name}`stageA`. -/
theorem stageA_two_mul_succ (e : ℕ) :
    stageA (2 * e + 1) = (diagStep (ofNat Code e) (stageA (2 * e)) (stageB (2 * e))).1 :=
  congrArg Prod.fst (stage_two_mul_succ e)

/-- Even stage transition for {name}`stageB`. -/
theorem stageB_two_mul_succ (e : ℕ) :
    stageB (2 * e + 1) = (diagStep (ofNat Code e) (stageA (2 * e)) (stageB (2 * e))).2 :=
  congrArg Prod.snd (stage_two_mul_succ e)

/-- Odd stage transition for {name}`stageA`. -/
theorem stageA_two_mul_add_one_succ (e : ℕ) :
    stageA (2 * e + 1 + 1) =
      (diagStep (ofNat Code e) (stageB (2 * e + 1)) (stageA (2 * e + 1))).2 :=
  congrArg Prod.fst (stage_two_mul_add_one_succ e)

/-- Odd stage transition for {name}`stageB`. -/
theorem stageB_two_mul_add_one_succ (e : ℕ) :
    stageB (2 * e + 1 + 1) =
      (diagStep (ofNat Code e) (stageB (2 * e + 1)) (stageA (2 * e + 1))).1 :=
  congrArg Prod.snd (stage_two_mul_add_one_succ e)

/-- Every jump {lean}`Z.jump` computes {name}`stageStep` uniformly in $`(s, \mathit{st})`. -/
theorem computableIn_jump_stageStep (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle} fun q : ℕ × (List Bool × List Bool) => stageStep q.1 q.2 := by
  let inp : ℕ × (List Bool × List Bool) → Code × List Bool × List Bool :=
    fun q => bif q.1.bodd then (ofNat Code q.1.div2, q.2.2, q.2.1)
      else (ofNat Code q.1.div2, q.2.1, q.2.2)
  have hcode : Primrec fun q : ℕ × (List Bool × List Bool) => ofNat Code q.1.div2 :=
    (Primrec.ofNat Code).comp (nat_div2.comp fst)
  have hin : Primrec inp :=
    Primrec.cond (nat_bodd.comp fst)
      (hcode.pair ((snd.comp snd).pair (fst.comp snd)))
      (hcode.pair snd)
  have hrun : ComputableIn {Z.jump.oracle} fun q : ℕ × (List Bool × List Bool) =>
      diagStep (inp q).1 (inp q).2.1 (inp q).2.2 :=
    (computableIn_jump_diagStep Z).comp hin.computableIn
  have hout : Primrec fun r : Bool × (List Bool × List Bool) =>
      bif r.1 then r.2.swap else r.2 :=
    Primrec.cond fst ((snd.comp snd).pair (fst.comp snd)) snd
  refine RecursiveIn.of_eq
    (hout.computableIn.comp (((nat_bodd.comp fst).computableIn).pair hrun)) fun q => ?_
  congr 1
  dsimp only [inp, stageStep]
  cases q.1.bodd <;> rfl

/-- Every jump {lean}`Z.jump` computes the full Kleene–Post stage sequence. -/
theorem computableIn_jump_stage (Z : Set ℕ) : ComputableIn {Z.jump.oracle} stage := by
  have hrec : ComputableIn {Z.jump.oracle} fun s : ℕ =>
      Nat.rec (motive := fun _ => List Bool × List Bool) ([], [])
        (fun n b => stageStep n b) s :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const ([], []))
      (h := fun (_ : ℕ) (q : ℕ × (List Bool × List Bool)) => stageStep q.1 q.2)
      ((computableIn_jump_stageStep Z).comp ComputableIn.snd)
  refine RecursiveIn.of_eq hrec fun s => congrArg Part.some ?_
  induction s with
  | zero => rfl
  | succ s ih => rw [stage, ← ih]

/-- Every jump {lean}`Z.jump` computes {name}`stageA`. -/
theorem computableIn_jump_stageA (Z : Set ℕ) : ComputableIn {Z.jump.oracle} stageA :=
  fst.computableIn.comp (computableIn_jump_stage Z)

/-- Every jump {lean}`Z.jump` computes {name}`stageB`. -/
theorem computableIn_jump_stageB (Z : Set ℕ) : ComputableIn {Z.jump.oracle} stageB :=
  snd.computableIn.comp (computableIn_jump_stage Z)

/-- {name}`stageA` is prefix-monotone from each stage to the next. -/
theorem stageA_prefix_succ (s : ℕ) : stageA s <+: stageA (s + 1) := by
  simp only [stageA, stage, stageStep]
  cases s.bodd
  · exact prefix_fst_diagStep _ _ _
  · exact prefix_snd_diagStep _ _ _

/-- {name}`stageB` is prefix-monotone from each stage to the next. -/
theorem stageB_prefix_succ (s : ℕ) : stageB s <+: stageB (s + 1) := by
  simp only [stageB, stage, stageStep]
  cases s.bodd
  · exact prefix_snd_diagStep _ _ _
  · exact prefix_fst_diagStep _ _ _

/-- {name}`stageA` strictly increases in length at every stage. -/
theorem length_stageA_lt_succ (s : ℕ) : (stageA s).length < (stageA (s + 1)).length := by
  simp only [stageA, stage, stageStep]
  cases s.bodd
  · exact length_lt_fst_diagStep _ _ _
  · exact length_lt_snd_diagStep _ _ _

/-- {name}`stageB` strictly increases in length at every stage. -/
theorem length_stageB_lt_succ (s : ℕ) : (stageB s).length < (stageB (s + 1)).length := by
  simp only [stageB, stage, stageStep]
  cases s.bodd
  · exact length_lt_snd_diagStep _ _ _
  · exact length_lt_fst_diagStep _ _ _

/-- *Coordinate coverage for {name}`stageA`.* By stage $`x + 1`, {name}`stageA` covers coordinate
{lean}`x`. -/
theorem lt_length_stageA_succ (x : ℕ) : x < (stageA (x + 1)).length :=
  (Nat.lt_succ_self x).trans_le ((strictMono_nat_of_lt_succ length_stageA_lt_succ).id_le (x + 1))

/-- *Coordinate coverage for {name}`stageB`.* By stage $`x + 1`, {name}`stageB` covers coordinate
{lean}`x`. -/
theorem lt_length_stageB_succ (x : ℕ) : x < (stageB (x + 1)).length :=
  (Nat.lt_succ_self x).trans_le ((strictMono_nat_of_lt_succ length_stageB_lt_succ).id_le (x + 1))

end KleenePost

/-! ### The Kleene–Post limit sets, totality, and Turing incomparability -/

/-- The first set constructed in the Kleene–Post finite-extension procedure below $`\emptyset'`. -/
noncomputable def kleenePostSetA : Set ℕ :=
  bitLimit KleenePost.stageA

/-- The second set constructed in the Kleene–Post finite-extension procedure below $`\emptyset'`. -/
noncomputable def kleenePostSetB : Set ℕ :=
  bitLimit KleenePost.stageB

/-- Unfolding {name}`kleenePostSetA`. -/
theorem kleenePostSetA_def : kleenePostSetA = bitLimit KleenePost.stageA :=
  (rfl)

/-- Unfolding {name}`kleenePostSetB`. -/
theorem kleenePostSetB_def : kleenePostSetB = bitLimit KleenePost.stageB :=
  (rfl)

/-- {lean}`x ∈ kleenePostSetA` iff
$`\operatorname{stageA}(s)[x]? = \operatorname{some}(\mathrm{true})` at some stage $`s`. -/
theorem mem_kleenePostSetA {x : ℕ} :
    x ∈ kleenePostSetA ↔ ∃ s, (KleenePost.stageA s)[x]? = some true :=
  mem_bitLimit

/-- {lean}`x ∈ kleenePostSetB` iff
$`\operatorname{stageB}(s)[x]? = \operatorname{some}(\mathrm{true})` at some stage $`s`. -/
theorem mem_kleenePostSetB {x : ℕ} :
    x ∈ kleenePostSetB ↔ ∃ s, (KleenePost.stageB s)[x]? = some true :=
  mem_bitLimit

/-- At any stage {lean}`s` covering {lean}`x`, {lean}`x ∈ kleenePostSetA` iff
{lean}`(KleenePost.stageA s)[x]? = some true`. -/
theorem mem_kleenePostSetA_iff_getElem?_of_lt {s x : ℕ} (hx : x < (KleenePost.stageA s).length) :
    x ∈ kleenePostSetA ↔ (KleenePost.stageA s)[x]? = some true :=
  mem_bitLimit_iff_getElem?_of_lt KleenePost.stageA_prefix_succ hx

/-- At any stage {lean}`s` covering {lean}`x`, {lean}`x ∈ kleenePostSetB` iff
{lean}`(KleenePost.stageB s)[x]? = some true`. -/
theorem mem_kleenePostSetB_iff_getElem?_of_lt {s x : ℕ} (hx : x < (KleenePost.stageB s).length) :
    x ∈ kleenePostSetB ↔ (KleenePost.stageB s)[x]? = some true :=
  mem_bitLimit_iff_getElem?_of_lt KleenePost.stageB_prefix_succ hx

/-- {name}`kleenePostSetA` extends {forward_lean (ns := TauCeti.KleenePost)}`stageA s` at every
stage {lean}`s`. -/
theorem extendsBits_kleenePostSetA (s : ℕ) : kleenePostSetA.ExtendsBits (KleenePost.stageA s) :=
  extendsBits_bitLimit KleenePost.stageA_prefix_succ s

/-- {name}`kleenePostSetB` extends {forward_lean (ns := TauCeti.KleenePost)}`stageB s` at every
stage {lean}`s`. -/
theorem extendsBits_kleenePostSetB (s : ℕ) : kleenePostSetB.ExtendsBits (KleenePost.stageB s) :=
  extendsBits_bitLimit KleenePost.stageB_prefix_succ s

/-- *Totality of the {name (full := TauCeti.KleenePost.stageA)}`stageA` partial stage-union oracle.*
-/
theorem dom_bitChainOracle_stageA_eq_univ :
    PFun.Dom (bitChainOracle KleenePost.stageA) = Set.univ :=
  dom_bitChainOracle_eq_univ_iff.2 fun x => ⟨x + 1, KleenePost.lt_length_stageA_succ x⟩

/-- *Totality of the {name (full := TauCeti.KleenePost.stageB)}`stageB` partial stage-union oracle.*
-/
theorem dom_bitChainOracle_stageB_eq_univ :
    PFun.Dom (bitChainOracle KleenePost.stageB) = Set.univ :=
  dom_bitChainOracle_eq_univ_iff.2 fun x => ⟨x + 1, KleenePost.lt_length_stageB_succ x⟩

/-- *Coherence and totality identify
{forward_lean (ns := TauCeti.KleenePost)}`bitChainOracle stageA` with
{lean}`kleenePostSetA.oracle`.* -/
theorem bitChainOracle_stageA_eq_oracle :
    bitChainOracle KleenePost.stageA = kleenePostSetA.oracle :=
  bitChainOracle_eq_oracle_bitLimit KleenePost.stageA_prefix_succ
    fun x => ⟨x + 1, KleenePost.lt_length_stageA_succ x⟩

/-- *Coherence and totality identify
{forward_lean (ns := TauCeti.KleenePost)}`bitChainOracle stageB` with
{lean}`kleenePostSetB.oracle`.* -/
theorem bitChainOracle_stageB_eq_oracle :
    bitChainOracle KleenePost.stageB = kleenePostSetB.oracle :=
  bitChainOracle_eq_oracle_bitLimit KleenePost.stageB_prefix_succ
    fun x => ⟨x + 1, KleenePost.lt_length_stageB_succ x⟩

/-- {name}`kleenePostSetA` is the unique set extending every
{forward_lean (ns := TauCeti.KleenePost)}`stageA s`. -/
theorem forall_extendsBits_stageA_iff {A : Set ℕ} :
    (∀ s, A.ExtendsBits (KleenePost.stageA s)) ↔ A = kleenePostSetA :=
  forall_extendsBits_iff_eq_bitLimit KleenePost.stageA_prefix_succ
    fun x => ⟨x + 1, KleenePost.lt_length_stageA_succ x⟩

/-- {name}`kleenePostSetB` is the unique set extending every
{forward_lean (ns := TauCeti.KleenePost)}`stageB s`. -/
theorem forall_extendsBits_stageB_iff {B : Set ℕ} :
    (∀ s, B.ExtendsBits (KleenePost.stageB s)) ↔ B = kleenePostSetB :=
  forall_extendsBits_iff_eq_bitLimit KleenePost.stageB_prefix_succ
    fun x => ⟨x + 1, KleenePost.lt_length_stageB_succ x⟩

/-- {name}`kleenePostSetA` is Turing reducible to {lean}`(∅ : Set ℕ).jump`. -/
theorem turingReducible_kleenePostSetA_jump_empty :
    TuringReducible kleenePostSetA.oracle (∅ : Set ℕ).jump.oracle :=
  turingReducible_bitLimit_of_computableIn KleenePost.stageA_prefix_succ
    (fun x => ⟨x + 1, KleenePost.lt_length_stageA_succ x⟩)
    (KleenePost.computableIn_jump_stageA ∅)

/-- {name}`kleenePostSetB` is Turing reducible to {lean}`(∅ : Set ℕ).jump`. -/
theorem turingReducible_kleenePostSetB_jump_empty :
    TuringReducible kleenePostSetB.oracle (∅ : Set ℕ).jump.oracle :=
  turingReducible_bitLimit_of_computableIn KleenePost.stageB_prefix_succ
    (fun x => ⟨x + 1, KleenePost.lt_length_stageB_succ x⟩)
    (KleenePost.computableIn_jump_stageB ∅)

/-- *Even diagonal requirements.* For every oracle program {lean}`c`, {lean}`c` relative to
{name}`kleenePostSetB` disagrees with {lean}`kleenePostSetA.oracle` at the witness
{lean}`(KleenePost.stageA (2 * encode c)).length`. -/
theorem eval_ne_oracle_kleenePostSetA (c : Code) :
    Code.eval kleenePostSetB.oracle c (KleenePost.stageA (2 * encode c)).length ≠
      kleenePostSetA.oracle (KleenePost.stageA (2 * encode c)).length := by
  have hA := extendsBits_kleenePostSetA (2 * encode c + 1)
  have hB := extendsBits_kleenePostSetB (2 * encode c + 1)
  rw [KleenePost.stageA_two_mul_succ, ofNat_encode] at hA
  rw [KleenePost.stageB_two_mul_succ, ofNat_encode] at hB
  exact KleenePost.eval_ne_oracle_of_extendsBits_diagStep hA hB

/-- *Odd diagonal requirements.* For every oracle program {lean}`c`, {lean}`c` relative to
{name}`kleenePostSetA` disagrees with {lean}`kleenePostSetB.oracle` at the witness
{lean}`(KleenePost.stageB (2 * encode c + 1)).length`. -/
theorem eval_ne_oracle_kleenePostSetB (c : Code) :
    Code.eval kleenePostSetA.oracle c (KleenePost.stageB (2 * encode c + 1)).length ≠
      kleenePostSetB.oracle (KleenePost.stageB (2 * encode c + 1)).length := by
  have hA := extendsBits_kleenePostSetA (2 * encode c + 1 + 1)
  have hB := extendsBits_kleenePostSetB (2 * encode c + 1 + 1)
  rw [KleenePost.stageA_two_mul_add_one_succ, ofNat_encode] at hA
  rw [KleenePost.stageB_two_mul_add_one_succ, ofNat_encode] at hB
  exact KleenePost.eval_ne_oracle_of_extendsBits_diagStep hB hA

/-- {name}`kleenePostSetA` is not Turing reducible to {name}`kleenePostSetB`. -/
theorem not_turingReducible_kleenePostSetA_kleenePostSetB :
    ¬TuringReducible kleenePostSetA.oracle kleenePostSetB.oracle := fun h => by
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 h
  exact eval_ne_oracle_kleenePostSetA c (congrFun hc _)

/-- {name}`kleenePostSetB` is not Turing reducible to {name}`kleenePostSetA`. -/
theorem not_turingReducible_kleenePostSetB_kleenePostSetA :
    ¬TuringReducible kleenePostSetB.oracle kleenePostSetA.oracle := fun h => by
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 h
  exact eval_ne_oracle_kleenePostSetB c (congrFun hc _)

/-- {name}`kleenePostSetA` is not computable. -/
theorem not_computablePred_mem_kleenePostSetA :
    ¬ComputablePred (· ∈ kleenePostSetA) := fun h =>
  not_turingReducible_kleenePostSetA_kleenePostSetB <|
    ((Set.turingReducible_empty_iff _).2 h).trans (Set.empty_turingReducible _)

/-- {name}`kleenePostSetB` is not computable. -/
theorem not_computablePred_mem_kleenePostSetB :
    ¬ComputablePred (· ∈ kleenePostSetB) := fun h =>
  not_turingReducible_kleenePostSetB_kleenePostSetA <|
    ((Set.turingReducible_empty_iff _).2 h).trans (Set.empty_turingReducible _)

/-- *The Kleene–Post theorem \[Soare, Theorem VI.1.2\].* There exist two Turing incomparable sets
both Turing reducible to {lean}`(∅ : Set ℕ).jump`. -/
theorem kleene_post :
    ∃ A B : Set ℕ,
      TuringReducible A.oracle (∅ : Set ℕ).jump.oracle ∧
        TuringReducible B.oracle (∅ : Set ℕ).jump.oracle ∧
          ¬TuringReducible A.oracle B.oracle ∧ ¬TuringReducible B.oracle A.oracle :=
  ⟨kleenePostSetA, kleenePostSetB,
    turingReducible_kleenePostSetA_jump_empty, turingReducible_kleenePostSetB_jump_empty,
    not_turingReducible_kleenePostSetA_kleenePostSetB,
    not_turingReducible_kleenePostSetB_kleenePostSetA⟩

/-- The Turing degree of {name}`kleenePostSetA` lies strictly between $`0` and $`0'`. -/
theorem degree_kleenePostSetA_mem_Ioo :
    toAntisymmetrization TuringReducible kleenePostSetA.oracle ∈
      Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
        (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) :=
  Set.degree_mem_Ioo_of_incomparable
    turingReducible_kleenePostSetA_jump_empty turingReducible_kleenePostSetB_jump_empty
    not_turingReducible_kleenePostSetA_kleenePostSetB
    not_turingReducible_kleenePostSetB_kleenePostSetA

/-- The Turing degree of {name}`kleenePostSetB` lies strictly between $`0` and $`0'`. -/
theorem degree_kleenePostSetB_mem_Ioo :
    toAntisymmetrization TuringReducible kleenePostSetB.oracle ∈
      Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
        (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) :=
  Set.degree_mem_Ioo_of_incomparable
    turingReducible_kleenePostSetB_jump_empty turingReducible_kleenePostSetA_jump_empty
    not_turingReducible_kleenePostSetB_kleenePostSetA
    not_turingReducible_kleenePostSetA_kleenePostSetB

/-- The Turing degrees of {name}`kleenePostSetA` and {name}`kleenePostSetB` are incomparable. -/
theorem incomparable_degree_kleenePostSetA_kleenePostSetB :
    ¬(toAntisymmetrization TuringReducible kleenePostSetA.oracle ≤
        toAntisymmetrization TuringReducible kleenePostSetB.oracle) ∧
      ¬(toAntisymmetrization TuringReducible kleenePostSetB.oracle ≤
        toAntisymmetrization TuringReducible kleenePostSetA.oracle) := by
  rw [turingDegree_le_iff, turingDegree_le_iff]
  exact ⟨not_turingReducible_kleenePostSetA_kleenePostSetB,
    not_turingReducible_kleenePostSetB_kleenePostSetA⟩

/-- *Degree form of the Kleene–Post theorem.* There exist two incomparable Turing degrees
strictly between $`0` and $`0'`. -/
theorem exists_incomparable_turingDegrees_mem_Ioo :
    ∃ A B : Set ℕ,
      toAntisymmetrization TuringReducible A.oracle ∈
        Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
          (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) ∧
      toAntisymmetrization TuringReducible B.oracle ∈
        Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
          (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) ∧
      ¬(toAntisymmetrization TuringReducible A.oracle ≤
          toAntisymmetrization TuringReducible B.oracle) ∧
      ¬(toAntisymmetrization TuringReducible B.oracle ≤
          toAntisymmetrization TuringReducible A.oracle) :=
  ⟨kleenePostSetA, kleenePostSetB,
    degree_kleenePostSetA_mem_Ioo, degree_kleenePostSetB_mem_Ioo,
    incomparable_degree_kleenePostSetA_kleenePostSetB.1,
    incomparable_degree_kleenePostSetA_kleenePostSetB.2⟩

/-! ### Satisfaction regimes -/

namespace KleenePost

/-- *General convergent-disagreement regime on {name}`kleenePostSetA`.* When {lean}`c` has a
convergent extension over {lean}`stageB (2 * encode c)` at witness
$`x = \operatorname{length}(\operatorname{stageA}(2 \cdot \operatorname{encode}(c)))`,
{forward_lean}`Code.eval kleenePostSetB.oracle c x` halts at some $`y` and
{forward_lean}`kleenePostSetA.oracle x` disagrees with {forward_lean}`Part.some y`. -/
theorem exists_mem_eval_and_oracle_kleenePostSetA_ne_of_hasConvergentExt {c : Code}
    (h : Code.HasConvergentExt c (stageA (2 * encode c)).length (stageB (2 * encode c))) :
    ∃ y : ℕ, y ∈ Code.eval kleenePostSetB.oracle c (stageA (2 * encode c)).length ∧
      kleenePostSetA.oracle (stageA (2 * encode c)).length ≠ Part.some y := by
  have hA := extendsBits_kleenePostSetA (2 * encode c + 1)
  have hB := extendsBits_kleenePostSetB (2 * encode c + 1)
  rw [stageA_two_mul_succ, ofNat_encode] at hA
  rw [stageB_two_mul_succ, ofNat_encode] at hB
  obtain ⟨y, hy⟩ := exists_mem_eval_and_oracle_ne_of_hasConvergentExt h
  exact ⟨y, hy hA hB⟩

/-- *General permanent-divergence regime on {name}`kleenePostSetA`.* When {lean}`c` has no
convergent extension over {lean}`stageB (2 * encode c)` at witness
$`x = \operatorname{length}(\operatorname{stageA}(2 \cdot \operatorname{encode}(c)))`,
{forward_lean}`Code.eval kleenePostSetB.oracle c x = Part.none` and the default extension places
{forward_lean}`x ∉ kleenePostSetA` ({forward_lean}`kleenePostSetA.oracle x = Part.some 0`). -/
theorem eval_eq_none_and_notMem_kleenePostSetA_of_not_hasConvergentExt {c : Code}
    (h : ¬Code.HasConvergentExt c (stageA (2 * encode c)).length (stageB (2 * encode c))) :
    Code.eval kleenePostSetB.oracle c (stageA (2 * encode c)).length = Part.none ∧
      (stageA (2 * encode c)).length ∉ kleenePostSetA ∧
      kleenePostSetA.oracle (stageA (2 * encode c)).length = Part.some 0 := by
  have hA := extendsBits_kleenePostSetA (2 * encode c + 1)
  rw [stageA_two_mul_succ, ofNat_encode] at hA
  exact eval_eq_none_and_notMem_of_not_hasConvergentExt h hA
    (extendsBits_kleenePostSetB (2 * encode c))

/-- *General convergent-disagreement regime on {name}`kleenePostSetB`.* When {lean}`c` has a
convergent extension over {lean}`stageA (2 * encode c + 1)` at witness
$`x = \operatorname{length}(\operatorname{stageB}(2 \cdot \operatorname{encode}(c) + 1))`,
{forward_lean}`Code.eval kleenePostSetA.oracle c x` halts at some $`y` and
{forward_lean}`kleenePostSetB.oracle x` disagrees with {forward_lean}`Part.some y`.
-/
theorem exists_mem_eval_and_oracle_kleenePostSetB_ne_of_hasConvergentExt {c : Code}
    (h : Code.HasConvergentExt c (stageB (2 * encode c + 1)).length (stageA (2 * encode c + 1))) :
    ∃ y : ℕ, y ∈ Code.eval kleenePostSetA.oracle c (stageB (2 * encode c + 1)).length ∧
      kleenePostSetB.oracle (stageB (2 * encode c + 1)).length ≠ Part.some y := by
  have hA := extendsBits_kleenePostSetA (2 * encode c + 1 + 1)
  have hB := extendsBits_kleenePostSetB (2 * encode c + 1 + 1)
  rw [stageA_two_mul_add_one_succ, ofNat_encode] at hA
  rw [stageB_two_mul_add_one_succ, ofNat_encode] at hB
  obtain ⟨y, hy⟩ := exists_mem_eval_and_oracle_ne_of_hasConvergentExt h
  exact ⟨y, hy hB hA⟩

/-- *General permanent-divergence regime on {name}`kleenePostSetB`.* When {lean}`c` has no
convergent extension over {lean}`stageA (2 * encode c + 1)` at witness
$`x = \operatorname{length}(\operatorname{stageB}(2 \cdot \operatorname{encode}(c) + 1))`,
{forward_lean}`Code.eval kleenePostSetA.oracle c x = Part.none` and the default extension places
{forward_lean}`x ∉ kleenePostSetB` ({forward_lean}`kleenePostSetB.oracle x = Part.some 0`). -/
theorem eval_eq_none_and_notMem_kleenePostSetB_of_not_hasConvergentExt {c : Code}
    (h : ¬Code.HasConvergentExt c (stageB (2 * encode c + 1)).length (stageA (2 * encode c + 1))) :
    Code.eval kleenePostSetA.oracle c (stageB (2 * encode c + 1)).length = Part.none ∧
      (stageB (2 * encode c + 1)).length ∉ kleenePostSetB ∧
      kleenePostSetB.oracle (stageB (2 * encode c + 1)).length = Part.some 0 := by
  have hB := extendsBits_kleenePostSetB (2 * encode c + 1 + 1)
  rw [stageB_two_mul_add_one_succ, ofNat_encode] at hB
  exact eval_eq_none_and_notMem_of_not_hasConvergentExt h hB
    (extendsBits_kleenePostSetA (2 * encode c + 1))

end KleenePost

end TauCeti
