/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Primrec
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Partrec.Search
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.RecursiveIn
import TauCeti.Data.List.Infix
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite binary oracle strings, forcing alternatives, and growing bit chains

In finite-extension constructions of sets $`A \subseteq \mathbb{N}`, a stage specifies a finite
binary initial segment {forward_lean}`(σ : List Bool)` of a characteristic function rather than a
finite set: coordinates below {forward_lean}`(σ : List Bool).length` have committed membership bits,
while coordinates at or above {forward_lean}`(σ : List Bool).length` are still uncommitted and
supply {name}`none` (no answer) to bounded oracle evaluations. Returning {name}`none` beyond
{forward_lean}`(σ : List Bool).length`, rather than {lean}`some 0`, ensures that a computation
succeeding against $`\sigma` genuinely reads only committed coordinates and therefore persists on
_every_ total set extending $`\sigma`.

This file develops the three components of that finite-extension machinery:

1. *Set extensions and bounded evaluation against binary strings.*
   {forward_lean}`Set.ExtendsBits A σ` asserts that $`A` agrees with $`\sigma` below
   {forward_lean}`(σ : List Bool).length`, and
   {forward_lean}`TauCeti.Oracle.Single.Code.bitAnswers σ` turns $`\sigma` into partial oracle
   answers {forward_lean}`((σ : List Bool)[(z : ℕ)]?).map Bool.toNat`. A successful run against
   {forward_lean (ns := TauCeti.Oracle.Single.Code)}`bitAnswers σ` has use at most
   {forward_lean}`(σ : List Bool).length`, persists under prefix extension of $`\sigma`, and
   computes a value of {forward_lean (ns := TauCeti.Oracle.Single.Code)}`eval (A : Set ℕ).oracle`
   for every set $`A` extending $`\sigma`; conversely, every value of
   {forward_lean (ns := TauCeti.Oracle.Single.Code)}`eval (A : Set ℕ).oracle` is already witnessed
   by some finite binary extension of $`\sigma` consistent with $`A`.
2. *The extension-or-permanent-divergence alternative and effective search.* For a program $`c`,
   input $`x`, and string $`\beta`,
   {forward_lean (ns := TauCeti.Oracle.Single.Code)}`HasConvergentExt c x β` asserts that some
   finite binary extension $`\beta ++ \delta` makes
   {forward_lean (ns := TauCeti.Oracle.Single.Code)}`evaln` halt on $`x`. Either such an extension
   exists—forcing a single output on every set extending $`\beta ++ \delta`—or
   {forward_lean (ns := TauCeti.Oracle.Single.Code)}`eval (Y : Set ℕ).oracle c x = Part.none` for
   _every_ set $`Y` extending $`\beta`
   ({forward (full := TauCeti.Oracle.Single.Code.exists_prefix_mem_eval_or_forall_eval_eq_none)}`exists_prefix_mem_eval_or_forall_eval_eq_none`).
   Unbounded search
   {forward (full := TauCeti.Oracle.Single.Code.findConvergentExt)}`findConvergentExt` via
   {name}`Nat.rfindOpt` makes witness extraction partial recursive
   ({forward (full := TauCeti.Oracle.Single.Code.partrec_findConvergentExt)}`partrec_findConvergentExt`)
   and shows that {forward (full := TauCeti.Oracle.Single.Code.HasConvergentExt)}`HasConvergentExt`
   is c.e.
   ({forward (full := TauCeti.Oracle.Single.Code.rePred_hasConvergentExt)}`rePred_hasConvergentExt`).
3. *Coherent growing chains of binary strings.* Given a prefix-monotone sequence $`\sigma s` of type
   {lean}`ℕ → List Bool` covering every coordinate, the partial union
   {forward}`TauCeti.bitChainOracle` applied to σs is total ({name}`PFun.Dom` equal to
   {name}`Set.univ`) and equals {forward}`TauCeti.bitLimit` σs, viewed as an oracle,
   {forward}`TauCeti.bitLimit` σs is the unique set in {lean}`Set ℕ` extending every stage
   $`\sigma s(s)`, and $`O`-computability of $`\sigma s` gives $`O`-computability of
   {forward}`TauCeti.bitLimit` σs.

## Main definitions

* {forward}`Set.ExtendsBits`: a set $`A \subseteq \mathbb{N}` agrees with a finite binary string
  {forward_lean}`(σ : List Bool)` below {forward_lean}`(σ : List Bool).length`.
* {forward}`TauCeti.Oracle.Single.Code.bitAnswers`: partial $`0`/$`1` oracle answers of a
  {lean}`List Bool`, answering {name}`none` beyond {forward_lean}`(σ : List Bool).length`.
* {forward}`TauCeti.Oracle.Single.Code.HasConvergentExt`: existence of a finite binary extension of
  $`\beta` on which $`c` halts at $`x`.
* {forward}`TauCeti.Oracle.Single.Code.findConvergentExt`: partial recursive search returning a
  convergent extension $`\delta` together with its
  {forward_lean (ns := TauCeti.Oracle.Single.Code)}`Halt` record.
* {forward}`TauCeti.bitLimit`: the limit set
  $`\{x \mid \exists s,\ \sigma s(s)[x]? = \operatorname{some}(\mathrm{true})\}` of a chain of bit
  strings.
* {forward}`TauCeti.bitChainOracle`: the partial oracle
  {forward_lean (ns := TauCeti.Oracle.Single.Code)}`fun (σs : ℕ → List Bool) x =>
  Nat.rfindOpt fun s => bitAnswers (σs s) x` formed by taking the first stage defining
  coordinate $`x`.

## Main results

* {forward}`TauCeti.Oracle.Single.Code.evaln_bitAnswers_use_le_length`,
  {forward}`TauCeti.Oracle.Single.Code.evaln_bitAnswers_of_prefix`,
  {forward}`TauCeti.Oracle.Single.Code.mem_eval_oracle_of_evaln_bitAnswers`,
  {forward}`TauCeti.Oracle.Single.Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle`: use
  bound, persistence, soundness, and completeness of bounded evaluation on binary oracle strings.
* {forward}`TauCeti.Oracle.Single.Code.exists_prefix_mem_eval_or_forall_eval_eq_none`: the
  *extension-or-permanent-divergence alternative*.
* {forward}`TauCeti.Oracle.Single.Code.partrec_findConvergentExt`,
  {forward}`TauCeti.Oracle.Single.Code.rePred_hasConvergentExt`: effectivity of convergent-extension
  search.
* {forward}`TauCeti.dom_bitChainOracle_iff`, {forward}`TauCeti.dom_bitChainOracle_eq_univ_iff`,
  {forward}`TauCeti.bitChainOracle_eq_oracle_bitLimit`,
  {forward}`TauCeti.forall_extendsBits_iff_eq_bitLimit`,
  {forward}`TauCeti.recursiveIn_bitChainOracle`,
  {forward}`TauCeti.turingReducible_bitLimit_of_computableIn`: totality, uniqueness, and Turing
  reducibility of the limit of a coherent covering bit chain.

## References

* S. C. Kleene and E. L. Post, _The upper semi-lattice of degrees of recursive unsolvability_,
  Ann. of Math. (2) *59* (1954), 379–407.
* R. I. Soare, _Recursively Enumerable Sets and Degrees_, Springer, 1987, Chapter VI.1.
-/

public section

open Encodable Primrec

/-! ### Sets extending finite binary strings -/

namespace Set

/-- A set {lean}`A : Set ℕ` *extends* a finite binary string {lean}`σ : List Bool` when membership
in {lean}`A` below {lean}`σ.length` agrees with the bits of {lean}`σ`: whenever
$`\sigma[z]? = \operatorname{some}(b)`, $`z \in A \iff b = \mathrm{true}`. -/
def ExtendsBits (A : Set ℕ) (σ : List Bool) : Prop :=
  ∀ ⦃z : ℕ⦄ ⦃b : Bool⦄, σ[z]? = some b → (z ∈ A ↔ b = true)

/-- Unfolding {name}`Set.ExtendsBits`. -/
theorem extendsBits_def (A : Set ℕ) (σ : List Bool) :
    A.ExtendsBits σ ↔ ∀ ⦃z : ℕ⦄ ⦃b : Bool⦄, σ[z]? = some b → (z ∈ A ↔ b = true) :=
  Iff.rfl

/-- If {lean}`A` extends {lean}`σ` and {lean}`σ[z]? = some b`, then {lean}`z ∈ A ↔ b = true`. -/
theorem ExtendsBits.mem_iff {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} {b : Bool} (hz : σ[z]? = some b) : z ∈ A ↔ b = true :=
  hA hz

/-- If {lean}`A` extends {lean}`σ` and {lean}`z < σ.length`, then {lean}`z ∈ A ↔ σ[z] = true`. -/
theorem ExtendsBits.mem_iff_getElem {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} (hz : z < σ.length) : z ∈ A ↔ σ[z] = true :=
  hA (List.getElem?_eq_getElem hz)

/-- {lean}`A` extends {lean}`σ` exactly when membership in {lean}`A` at every index
$`z < \operatorname{length}(\sigma)` matches $`\sigma[z]`. -/
theorem extendsBits_iff_getElem {A : Set ℕ} {σ : List Bool} :
    A.ExtendsBits σ ↔ ∀ (z : ℕ) (hz : z < σ.length), z ∈ A ↔ σ[z] = true := by
  constructor
  · intro h z hz
    exact h.mem_iff_getElem hz
  · intro h z b hz
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    exact h z hlt

/-- Every set extends the empty binary string. -/
@[simp]
theorem extendsBits_nil (A : Set ℕ) : A.ExtendsBits [] := by
  intro _ _ hz
  simp at hz

/-- If {lean}`A` extends {lean}`τ` and {lean}`σ` is a prefix of {lean}`τ`, then {lean}`A` extends
{lean}`σ`. -/
theorem ExtendsBits.of_prefix {A : Set ℕ} {σ τ : List Bool} (hA : A.ExtendsBits τ)
    (hστ : σ <+: τ) : A.ExtendsBits σ := by
  intro z b hz
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  exact hA (List.prefix_iff_getElem?.1 hστ z hlt)

/-- Extending $`\sigma ++ \tau` means extending {lean}`σ` and agreeing with {lean}`τ` shifted by
{lean}`σ.length`. -/
theorem extendsBits_append {A : Set ℕ} {σ τ : List Bool} :
    A.ExtendsBits (σ ++ τ) ↔
      A.ExtendsBits σ ∧ ∀ ⦃z : ℕ⦄ ⦃b : Bool⦄, τ[z]? = some b → (σ.length + z ∈ A ↔ b = true) := by
  constructor
  · intro h
    refine ⟨h.of_prefix (List.prefix_append σ τ), fun z b hz => h ?_⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hz
  · rintro ⟨hσ, hτ⟩ z b hz
    by_cases hlt : z < σ.length
    · rw [List.getElem?_append_left hlt] at hz
      exact hσ hz
    · have hle : σ.length ≤ z := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hz
      have heq : σ.length + (z - σ.length) = z := Nat.add_sub_cancel' hle
      exact heq ▸ hτ hz

/-- Extending $`\sigma ++ [b]` means extending {lean}`σ` and matching {lean}`b` at coordinate
{lean}`σ.length`. -/
@[simp]
theorem extendsBits_concat {A : Set ℕ} {σ : List Bool} {b : Bool} :
    A.ExtendsBits (σ ++ [b]) ↔ A.ExtendsBits σ ∧ (σ.length ∈ A ↔ b = true) := by
  rw [extendsBits_append]
  refine and_congr_right fun _ => ⟨fun h => by simpa using h (z := 0) rfl, fun h z b' hz => ?_⟩
  cases z with
  | zero =>
    obtain rfl : b' = b := by simpa using hz.symm
    simpa using h
  | succ z => simp at hz

/-- Extending a singleton binary string $`[b]` means matching {lean}`b` at coordinate $`0`. -/
@[simp]
theorem extendsBits_singleton {A : Set ℕ} {b : Bool} :
    A.ExtendsBits [b] ↔ (0 ∈ A ↔ b = true) := by
  simpa using extendsBits_concat (A := A) (σ := []) (b := b)

/-- At an address where {lean}`σ[z]? = some b`, the characteristic function
{lean}`A.indicator (1 : ℕ → ℕ)` of any set {lean}`A` extending {lean}`σ` equals {lean}`b.toNat`. -/
theorem ExtendsBits.indicator_eq_toNat {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} {b : Bool} (hz : σ[z]? = some b) : A.indicator (1 : ℕ → ℕ) z = b.toNat := by
  have hmem := hA hz
  by_cases h : z ∈ A <;> cases b <;> simp_all

/-- At an address where {lean}`σ[z]? = some b`, the set oracle {lean}`A.oracle` of any set {lean}`A`
extending {lean}`σ` answers {lean}`Part.some b.toNat`. -/
theorem ExtendsBits.oracle_eq_some_toNat {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} {b : Bool} (hz : σ[z]? = some b) : A.oracle z = Part.some b.toNat := by
  simp [hA.indicator_eq_toNat hz]

/-- The finite set {lean}`({z : ℕ | σ[z]? = some true} : Set ℕ)` extends {lean}`σ`. -/
@[simp]
theorem extendsBits_setOf_getElem?_eq_some_true {σ : List Bool} :
    {z : ℕ | σ[z]? = some true}.ExtendsBits σ := by
  intro z b hz
  simp [hz]

/-- Every set {lean}`A` extends its length-{lean}`m` membership prefix
{lean}`(List.range m).map fun z => decide (z ∈ A)`. -/
theorem extendsBits_map_range (A : Set ℕ) [DecidablePred (· ∈ A)] (m : ℕ) :
    A.ExtendsBits ((List.range m).map fun z => decide (z ∈ A)) := by
  rw [extendsBits_iff_getElem]
  simp

/-- If {lean}`A` extends {lean}`σ` and {lean}`σ.length ≤ m`, then {lean}`σ` is a prefix of the
length-{lean}`m` membership prefix of {lean}`A`. -/
theorem ExtendsBits.prefix_map_range {A : Set ℕ} [DecidablePred (· ∈ A)] {σ : List Bool}
    (hA : A.ExtendsBits σ) {m : ℕ} (hm : σ.length ≤ m) :
    σ <+: (List.range m).map fun z => decide (z ∈ A) := by
  rw [List.prefix_iff_getElem?]
  intro z hz
  rw [List.getElem?_map, List.getElem?_range (hz.trans_le hm), Option.map_some, Option.some.injEq]
  exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (hA (List.getElem?_eq_getElem hz)))

end Set

/-! ### Bounded evaluation against binary strings and the forcing alternative -/

namespace TauCeti.Oracle.Single.Code

/-- The partial oracle answers supplied by a finite binary string {lean}`σ : List Bool`:
{forward_lean}`some (b : Bool).toNat` when $`\sigma[z]? = \operatorname{some}(b)`, and {name}`none`
for addresses {lean}`z ≥ σ.length`. -/
def bitAnswers (σ : List Bool) (z : ℕ) : Option ℕ :=
  (σ[z]?).map Bool.toNat

/-- Unfolding {name}`bitAnswers`. -/
theorem bitAnswers_def (σ : List Bool) (z : ℕ) : bitAnswers σ z = (σ[z]?).map Bool.toNat :=
  (rfl)

/-- The empty binary string supplies no oracle answers. -/
theorem bitAnswers_nil (z : ℕ) : bitAnswers [] z = none :=
  (rfl)

/-- {lean}`bitAnswers σ z = none` iff {lean}`z` is at or beyond {lean}`σ.length`. -/
@[simp]
theorem bitAnswers_eq_none_iff {σ : List Bool} {z : ℕ} :
    bitAnswers σ z = none ↔ σ.length ≤ z := by
  simp [bitAnswers]

/-- Beyond {lean}`σ.length`, {lean}`bitAnswers σ` answers {name}`none`. -/
@[simp]
theorem bitAnswers_eq_none_of_le {σ : List Bool} {z : ℕ} (hz : σ.length ≤ z) :
    bitAnswers σ z = none :=
  bitAnswers_eq_none_iff.2 hz

/-- Below {lean}`σ.length`, {lean}`bitAnswers σ` answers {lean}`some σ[z].toNat`. -/
@[simp]
theorem bitAnswers_of_lt {σ : List Bool} {z : ℕ} (hz : z < σ.length) :
    bitAnswers σ z = some σ[z].toNat := by
  simp [bitAnswers, hz]

/-- {lean}`bitAnswers σ z` is defined iff {lean}`z < σ.length`. -/
@[simp]
theorem isSome_bitAnswers (σ : List Bool) (z : ℕ) :
    (bitAnswers σ z).isSome = decide (z < σ.length) := by
  by_cases hz : z < σ.length
  · simp [hz]
  · simp [hz, Nat.le_of_not_lt hz]

/-- {lean}`bitAnswers σ z = some y` iff {lean}`σ` defines a bit $`b` at {lean}`z` with
{forward_lean}`(b : Bool).toNat = y`. -/
theorem bitAnswers_eq_some_iff {σ : List Bool} {z y : ℕ} :
    bitAnswers σ z = some y ↔ ∃ b : Bool, σ[z]? = some b ∧ b.toNat = y :=
  Option.map_eq_some_iff

/-- When {lean}`σ[z]? = some b`, {lean}`bitAnswers σ z = some b.toNat`. -/
theorem bitAnswers_of_getElem? {σ : List Bool} {z : ℕ} {b : Bool} (h : σ[z]? = some b) :
    bitAnswers σ z = some b.toNat := by
  simp [bitAnswers, h]

/-- Prefix extension preserves all answers below the shorter string's length. -/
theorem bitAnswers_of_prefix {σ τ : List Bool} (hστ : σ <+: τ) {z : ℕ} (hz : z < σ.length) :
    bitAnswers τ z = bitAnswers σ z := by
  have hget : τ[z]? = some σ[z] := List.prefix_iff_getElem?.1 hστ z hz
  simp [bitAnswers, hz, hget]

/-- If {lean}`A` extends {lean}`σ`, then {lean}`setAnswers A` agrees with {lean}`bitAnswers σ` below
{lean}`σ.length`. -/
theorem setAnswers_eq_bitAnswers_of_extendsBits {A : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {z : ℕ} (hz : z < σ.length) :
    setAnswers A z = bitAnswers σ z := by
  rw [setAnswers_apply, bitAnswers_of_lt hz, hA.indicator_eq_toNat (List.getElem?_eq_getElem hz)]

/-- {name}`bitAnswers` is primitive recursive in the binary string and the address. -/
theorem primrec₂_bitAnswers : Primrec₂ bitAnswers :=
  option_map list_getElem? (bool_toNat.comp snd).to₂

/-- Bounded evaluation against {forward_lean}`bitAnswers σ` is primitive recursive in $`\sigma`, the
fuel, the program, and the input. -/
theorem primrec_evaln_bitAnswers :
    Primrec fun p : List Bool × ℕ × Code × ℕ => evaln (bitAnswers p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_evaln primrec₂_bitAnswers

/-- A successful bounded run against {lean}`bitAnswers σ` has use at most {lean}`σ.length`. -/
theorem evaln_bitAnswers_use_le_length {σ : List Bool} {k : ℕ} {c : Code} {n : ℕ} {d : Halt}
    (h : evaln (bitAnswers σ) k c n = some d) : d.use ≤ σ.length :=
  evaln_use_le_of_forall_eq_none (fun _ hz => bitAnswers_eq_none_of_le hz) h

/-- *Persistence along binary extensions.* A successful run against {lean}`bitAnswers σ` succeeds
with the same output and use against {lean}`bitAnswers τ` whenever $`\sigma <+: \tau`. -/
theorem evaln_bitAnswers_of_prefix {σ τ : List Bool} (hστ : σ <+: τ) {k : ℕ} {c : Code} {n : ℕ}
    {d : Halt} (h : evaln (bitAnswers σ) k c n = some d) :
    evaln (bitAnswers τ) k c n = some d :=
  evaln_eq_some_of_eqOn h fun _ hz =>
    (bitAnswers_of_prefix hστ ((Set.mem_Iio.1 hz).trans_le (evaln_bitAnswers_use_le_length h))).symm

/-- A successful run against {lean}`bitAnswers σ` succeeds with the same output and use against
{lean}`setAnswers A` for every set {lean}`A` extending {lean}`σ`. -/
theorem evaln_setAnswers_of_evaln_bitAnswers {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {k : ℕ} {c : Code} {n : ℕ} {d : Halt} (h : evaln (bitAnswers σ) k c n = some d) :
    evaln (setAnswers A) k c n = some d :=
  evaln_eq_some_of_eqOn h fun _ hz =>
    (setAnswers_eq_bitAnswers_of_extendsBits hA
      ((Set.mem_Iio.1 hz).trans_le (evaln_bitAnswers_use_le_length h))).symm

/-- *Soundness on all set extensions.* If {lean}`evaln (bitAnswers σ) k c n = some d`, then
{lean}`d.output` belongs to {lean}`eval A.oracle c n` for every set {lean}`A` extending {lean}`σ`.
-/
theorem mem_eval_oracle_of_evaln_bitAnswers {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {k : ℕ} {c : Code} {n : ℕ} {d : Halt} (h : evaln (bitAnswers σ) k c n = some d) :
    d.output ∈ eval A.oracle c n :=
  evaln_sound (evaln_setAnswers_of_evaln_bitAnswers hA h) (by simp)

/-- *Completeness by finite extension.* If {lean}`A` extends {lean}`σ` and
{lean}`y ∈ eval A.oracle c n`, then {lean}`σ` has a finite suffix $`\delta` such that {lean}`A`
extends $`\sigma ++ \delta` and {forward_lean}`evaln (bitAnswers (σ ++ δ))` halts on {lean}`n` with
output {lean}`y`. -/
theorem exists_append_evaln_bitAnswers_of_mem_eval_oracle {A : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {c : Code} {n y : ℕ} (hy : y ∈ eval A.oracle c n) :
    ∃ (δ : List Bool) (k : ℕ) (d : Halt),
      A.ExtendsBits (σ ++ δ) ∧ evaln (bitAnswers (σ ++ δ)) k c n = some d ∧ d.output = y := by
  classical
  obtain ⟨k, d, hd, rfl⟩ := exists_evaln_eq_some_of_mem_eval (σ := setAnswers A) (by simp) hy
  let m := max σ.length k
  let τ := (List.range m).map fun z => decide (z ∈ A)
  have hστ : σ <+: τ := hA.prefix_map_range (le_max_left _ _)
  obtain ⟨δ, hδ⟩ := hστ
  have hAτ : A.ExtendsBits (σ ++ δ) := hδ.symm ▸ Set.extendsBits_map_range A m
  refine ⟨δ, k, d, hAτ, evaln_eq_some_of_eqOn hd fun z hz => ?_, rfl⟩
  have hzlen : z < (σ ++ δ).length := by
    have huse := evaln_use_le hd
    have hlen : (σ ++ δ).length = m := by simp [hδ, τ]
    exact (Set.mem_Iio.1 hz).trans_le (huse.trans ((le_max_right _ _).trans_eq hlen.symm))
  exact setAnswers_eq_bitAnswers_of_extendsBits hAτ hzlen

/-- {lean}`HasConvergentExt c x β` holds when some finite binary extension $`\beta ++ \delta` makes
bounded evaluation of {lean}`c` at {lean}`x` succeed at some fuel $`k`. -/
def HasConvergentExt (c : Code) (x : ℕ) (β : List Bool) : Prop :=
  ∃ (δ : List Bool) (k : ℕ), (evaln (bitAnswers (β ++ δ)) k c x).isSome

/-- Unfolding {name}`HasConvergentExt`. -/
theorem hasConvergentExt_def (c : Code) (x : ℕ) (β : List Bool) :
    HasConvergentExt c x β ↔
      ∃ (δ : List Bool) (k : ℕ), (evaln (bitAnswers (β ++ δ)) k c x).isSome :=
  Iff.rfl

/-- {lean}`HasConvergentExt c x β` holds exactly when some prefix extension $`\beta'` of {lean}`β`
forces {name}`eval` at {lean}`x` to converge to a single value $`y` on every set extending
$`\beta'`. -/
theorem hasConvergentExt_iff_exists_prefix {c : Code} {x : ℕ} {β : List Bool} :
    HasConvergentExt c x β ↔
      ∃ β' : List Bool, β <+: β' ∧
        ∃ y : ℕ, ∀ Y : Set ℕ, Y.ExtendsBits β' → y ∈ eval Y.oracle c x := by
  constructor
  · rintro ⟨δ, k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨β ++ δ, List.prefix_append β δ, d.output,
      fun _ hY => mem_eval_oracle_of_evaln_bitAnswers hY hd⟩
  · rintro ⟨β', ⟨δ, rfl⟩, y, hy⟩
    have hmem := hy {z | (β ++ δ)[z]? = some true} Set.extendsBits_setOf_getElem?_eq_some_true
    obtain ⟨δ', k, d, -, hd, -⟩ :=
      exists_append_evaln_bitAnswers_of_mem_eval_oracle
        Set.extendsBits_setOf_getElem?_eq_some_true hmem
    rw [List.append_assoc] at hd
    exact ⟨δ ++ δ', k, by simp [hd]⟩

/-- {lean}`HasConvergentExt c x β` holds exactly when {forward_lean}`eval (Y : Set ℕ).oracle c x`
halts for at least one set $`Y` extending {lean}`β`. -/
theorem hasConvergentExt_iff_exists_extendsBits_dom {c : Code} {x : ℕ} {β : List Bool} :
    HasConvergentExt c x β ↔ ∃ Y : Set ℕ, Y.ExtendsBits β ∧ (eval Y.oracle c x).Dom := by
  constructor
  · rintro ⟨δ, k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    have hY : {z | (β ++ δ)[z]? = some true}.ExtendsBits (β ++ δ) :=
      Set.extendsBits_setOf_getElem?_eq_some_true
    exact ⟨_, hY.of_prefix (List.prefix_append β δ),
      Part.dom_iff_mem.2 ⟨d.output, mem_eval_oracle_of_evaln_bitAnswers hY hd⟩⟩
  · rintro ⟨Y, hY, hdom⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨δ, k, d, -, hd, -⟩ := exists_append_evaln_bitAnswers_of_mem_eval_oracle hY hy
    exact ⟨δ, k, by simp [hd]⟩

/-- Negating {name}`HasConvergentExt`: when no finite binary extension makes {name}`evaln` succeed,
{lean}`c` diverges ({name}`Part.none`) at {lean}`x` relative to _every_ set $`Y` extending
{lean}`β`. -/
theorem not_hasConvergentExt_iff {c : Code} {x : ℕ} {β : List Bool} :
    ¬HasConvergentExt c x β ↔ ∀ Y : Set ℕ, Y.ExtendsBits β → eval Y.oracle c x = Part.none := by
  rw [hasConvergentExt_iff_exists_extendsBits_dom]
  push Not
  exact forall₂_congr fun _ _ => Part.eq_none_iff'.symm

/-- *The extension-or-permanent-divergence alternative.* Given a program {lean}`c`, input {lean}`x`,
and finite binary string {lean}`β`, either some finite binary extension $`\beta'` of {lean}`β`
forces {forward_lean}`eval (Y : Set ℕ).oracle c x` to converge to a common output $`y` for all $`Y`
extending $`\beta'`, or {forward_lean}`eval (Y : Set ℕ).oracle c x` diverges for every $`Y`
extending {lean}`β`. -/
theorem exists_prefix_mem_eval_or_forall_eval_eq_none (c : Code) (x : ℕ) (β : List Bool) :
    (∃ β' : List Bool, β <+: β' ∧
        ∃ y : ℕ, ∀ Y : Set ℕ, Y.ExtendsBits β' → y ∈ eval Y.oracle c x) ∨
      (∀ Y : Set ℕ, Y.ExtendsBits β → eval Y.oracle c x = Part.none) := by
  by_cases h : HasConvergentExt c x β
  · exact Or.inl (hasConvergentExt_iff_exists_prefix.1 h)
  · exact Or.inr (not_hasConvergentExt_iff.1 h)

/-- {name}`Code.zero` has a convergent binary extension over every {lean}`β` at every input
{lean}`x` (already with empty suffix {lean}`[]` at fuel $`x + 1`). -/
theorem hasConvergentExt_zero (x : ℕ) (β : List Bool) : HasConvergentExt zero x β := by
  rw [hasConvergentExt_def]
  refine ⟨[], x + 1, ?_⟩
  rw [List.append_nil, Option.isSome_iff_exists]
  exact ⟨⟨0, 0⟩, evaln_succ_zero_eq_some.2 ⟨Nat.le_refl _, rfl⟩⟩

/-- {name}`Code.oracle` has a convergent binary extension over every {lean}`β` at every input
{lean}`x`, obtained by padding {lean}`β` with {name}`false` bits past coordinate {lean}`x`. -/
theorem hasConvergentExt_oracle (x : ℕ) (β : List Bool) : HasConvergentExt oracle x β := by
  let δ := List.replicate (x + 1 - β.length) false
  have hx : x < (β ++ δ).length := by simp [δ]; omega
  rw [hasConvergentExt_def]
  refine ⟨δ, x + 1, ?_⟩
  rw [Option.isSome_iff_exists]
  exact ⟨⟨(β ++ δ)[x].toNat, x + 1⟩,
    evaln_succ_oracle_eq_some.2 ⟨Nat.le_refl _, _, bitAnswers_of_lt hx, rfl⟩⟩

/-- Partial recursive search for a finite binary suffix $`\delta` and halting record $`d` witnessing
a convergent run of {lean}`c` at {lean}`x` over $`\beta ++ \delta`. -/
def findConvergentExt (c : Code) (x : ℕ) (β : List Bool) : Part (List Bool × Halt) :=
  Nat.rfindOpt fun n =>
    (decode (α := List Bool × ℕ) n).bind fun p =>
      (evaln (bitAnswers (β ++ p.1)) p.2 c x).map fun d => (p.1, d)

/-- Unfolding {name}`findConvergentExt`. -/
theorem findConvergentExt_def (c : Code) (x : ℕ) (β : List Bool) :
    findConvergentExt c x β =
      Nat.rfindOpt fun n =>
        (decode (α := List Bool × ℕ) n).bind fun p =>
          (evaln (bitAnswers (β ++ p.1)) p.2 c x).map fun d => (p.1, d) :=
  (rfl)

/-- {name}`findConvergentExt` is partial recursive uniformly in $`(c, x, \beta)`. -/
theorem partrec_findConvergentExt :
    Partrec fun q : Code × ℕ × List Bool => findConvergentExt q.1 q.2.1 q.2.2 := by
  have heval : Primrec fun r : ((Code × ℕ × List Bool) × ℕ) × (List Bool × ℕ) =>
      evaln (bitAnswers (r.1.1.2.2 ++ r.2.1)) r.2.2 r.1.1.1 r.1.1.2.1 :=
    primrec_evaln_bitAnswers.comp <|
      (list_append.comp (snd.comp (snd.comp (fst.comp fst))) (fst.comp snd)).pair <|
        (snd.comp snd).pair <|
          (fst.comp (fst.comp fst)).pair (fst.comp (snd.comp (fst.comp fst)))
  have hmk : Primrec₂ fun (r : ((Code × ℕ × List Bool) × ℕ) × (List Bool × ℕ)) (d : Halt) =>
      (r.2.1, d) := ((fst.comp snd).comp fst).pair snd
  have hbody : Primrec₂ fun (u : (Code × ℕ × List Bool) × ℕ) (p : List Bool × ℕ) =>
      (evaln (bitAnswers (u.1.2.2 ++ p.1)) p.2 u.1.1 u.1.2.1).map fun d => (p.1, d) :=
    (option_map heval hmk).to₂
  have hdec : Primrec fun u : (Code × ℕ × List Bool) × ℕ => decode (α := List Bool × ℕ) u.2 :=
    (Primrec.decode (α := List Bool × ℕ)).comp snd
  exact Partrec.rfindOpt (option_bind hdec hbody).to₂.to_comp

/-- {lean}`findConvergentExt c x β` halts if and only if {lean}`HasConvergentExt c x β` holds. -/
@[simp]
theorem dom_findConvergentExt_iff {c : Code} {x : ℕ} {β : List Bool} :
    (findConvergentExt c x β).Dom ↔ HasConvergentExt c x β := by
  rw [findConvergentExt, Nat.rfindOpt_dom, HasConvergentExt]
  constructor
  · rintro ⟨n, ⟨δ, d⟩, hmem⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hmem
    obtain ⟨⟨δ', k⟩, -, d', hd, -⟩ := hmem
    exact ⟨δ', k, by simp [hd]⟩
  · rintro ⟨δ, k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨encode (δ, k), (δ, d), by simp [hd]⟩

/-- Existence of a convergent binary extension is a c.e. predicate uniformly in $`(c, x, \beta)`. -/
theorem rePred_hasConvergentExt :
    REPred fun q : Code × ℕ × List Bool => HasConvergentExt q.1 q.2.1 q.2.2 :=
  partrec_findConvergentExt.dom_re.of_eq fun _ => dom_findConvergentExt_iff

/-- {lean}`w ∈ findConvergentExt c x β` iff {lean}`w` comes from the least code $`n` decoding to
$`(w_1, k)` for which
$`\operatorname{evaln}(\operatorname{bitAnswers}(\beta \mathbin{+\!\!+} w_1), k, c, x) = \operatorname{some}(w_2)`. -/
theorem mem_findConvergentExt_iff {c : Code} {x : ℕ} {β : List Bool} {w : List Bool × Halt} :
    w ∈ findConvergentExt c x β ↔
      ∃ n k, decode (α := List Bool × ℕ) n = some (w.1, k) ∧
        evaln (bitAnswers (β ++ w.1)) k c x = some w.2 ∧
        ∀ m < n, ∀ δ j, decode (α := List Bool × ℕ) m = some (δ, j) →
          evaln (bitAnswers (β ++ δ)) j c x = none := by
  simp only [findConvergentExt, Nat.mem_rfindOpt_iff, Option.bind_eq_some_iff,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, ⟨⟨δ, k⟩, hdec, d, hd, hpair⟩, hmin⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair.symm
    exact ⟨n, k, hdec, hd, fun m hm δ' j hdecm => by simpa [hdecm] using hmin m hm⟩
  · rintro ⟨n, k, hdec, hd, hmin⟩
    refine ⟨n, ⟨(w.1, k), hdec, w.2, hd, Prod.eta w⟩, fun m hm => ?_⟩
    cases hdecm : decode (α := List Bool × ℕ) m with
    | none => simp
    | some p => simp [hmin m hm p.1 p.2 hdecm]

/-- Every output $`(\delta, d)` of {lean}`findConvergentExt c x β` comes from a successful run of
{name}`evaln` against {forward_lean}`bitAnswers (β ++ δ)` at some fuel $`k`. -/
theorem exists_evaln_of_mem_findConvergentExt {c : Code} {x : ℕ} {β : List Bool}
    {w : List Bool × Halt} (hw : w ∈ findConvergentExt c x β) :
    ∃ k : ℕ, evaln (bitAnswers (β ++ w.1)) k c x = some w.2 := by
  obtain ⟨_, k, -, hk, -⟩ := mem_findConvergentExt_iff.1 hw
  exact ⟨k, hk⟩

/-- If {lean}`w ∈ findConvergentExt c x β`, then {lean}`w.2.output ∈ eval Y.oracle c x` for every
set {lean}`Y` extending {lean}`β ++ w.1`. -/
theorem mem_eval_oracle_of_mem_findConvergentExt {c : Code} {x : ℕ} {β : List Bool}
    {w : List Bool × Halt} (hw : w ∈ findConvergentExt c x β) {Y : Set ℕ}
    (hY : Y.ExtendsBits (β ++ w.1)) : w.2.output ∈ eval Y.oracle c x := by
  obtain ⟨k, hk⟩ := exists_evaln_of_mem_findConvergentExt hw
  exact mem_eval_oracle_of_evaln_bitAnswers hY hk

end TauCeti.Oracle.Single.Code

/-! ### Coherent growing chains of binary strings -/

namespace TauCeti

open Oracle.Single

/-- The limit set of a sequence of binary strings {lean}`σs : ℕ → List Bool`: the coordinates
assigned {name}`true` at some stage. -/
def bitLimit (σs : ℕ → List Bool) : Set ℕ :=
  {x | ∃ s, (σs s)[x]? = some true}

/-- {lean}`x ∈ bitLimit σs` exactly when $`\sigma s(s)[x]? = \operatorname{some}(\mathrm{true})` at
some stage $`s`. -/
@[simp]
theorem mem_bitLimit {σs : ℕ → List Bool} {x : ℕ} :
    x ∈ bitLimit σs ↔ ∃ s, (σs s)[x]? = some true :=
  Iff.rfl

/-- The partial oracle formed from a stage sequence of binary strings by taking the answer at the
first stage whose length covers the queried coordinate. -/
def bitChainOracle (σs : ℕ → List Bool) : ℕ →. ℕ :=
  fun x => Nat.rfindOpt fun s => Code.bitAnswers (σs s) x

/-- Evaluating {name}`bitChainOracle` at {lean}`x`. -/
theorem bitChainOracle_apply (σs : ℕ → List Bool) (x : ℕ) :
    bitChainOracle σs x = Nat.rfindOpt fun s => Code.bitAnswers (σs s) x :=
  (rfl)

/-- Along a prefix-monotone sequence of binary strings, {lean}`bitLimit σs` extends every stage
{lean}`σs s`. -/
theorem extendsBits_bitLimit {σs : ℕ → List Bool} (hpref : ∀ s, σs s <+: σs (s + 1)) (s : ℕ) :
    (bitLimit σs).ExtendsBits (σs s) := by
  intro x b hxs
  rw [mem_bitLimit]
  exact ⟨fun ⟨t, hxt⟩ => List.eq_of_forall_prefix_succ_of_getElem?_eq_some hpref hxs hxt,
    fun hb => ⟨s, hb ▸ hxs⟩⟩

/-- Along a prefix-monotone sequence, at any stage {lean}`s` covering {lean}`x`,
{lean}`x ∈ bitLimit σs` iff {lean}`(σs s)[x]? = some true`. -/
theorem mem_bitLimit_iff_getElem?_of_lt {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) {s x : ℕ} (hx : x < (σs s).length) :
    x ∈ bitLimit σs ↔ (σs s)[x]? = some true :=
  extendsBits_bitLimit hpref s (List.getElem?_eq_getElem hx) |>.trans
    ⟨fun h => by simp [hx, h], fun h => by simpa [hx] using h⟩

/-- Along a prefix-monotone sequence, at any stage {lean}`s` covering {lean}`x`,
{lean}`x ∉ bitLimit σs` iff {lean}`(σs s)[x]? = some false`. -/
theorem notMem_bitLimit_iff_getElem?_of_lt {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) {s x : ℕ} (hx : x < (σs s).length) :
    x ∉ bitLimit σs ↔ (σs s)[x]? = some false := by
  rw [mem_bitLimit_iff_getElem?_of_lt hpref hx, List.getElem?_eq_getElem hx]
  cases (σs s)[x] <;> simp

/-- {lean}`bitChainOracle σs` is defined at {lean}`x` iff some stage $`\sigma s(s)` covers
coordinate {lean}`x`. -/
@[simp]
theorem dom_bitChainOracle_iff {σs : ℕ → List Bool} {x : ℕ} :
    (bitChainOracle σs x).Dom ↔ ∃ s, x < (σs s).length := by
  rw [bitChainOracle_apply, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨s, y, hy⟩
    obtain ⟨b, hb, -⟩ := Code.bitAnswers_eq_some_iff.1 hy
    exact ⟨s, (List.getElem?_eq_some_iff.1 hb).1⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (σs s)[x].toNat, Code.bitAnswers_of_lt hs⟩

/-- Along a prefix-monotone chain of binary strings, {lean}`y ∈ bitChainOracle σs x` iff
{lean}`∃ s, Code.bitAnswers (σs s) x = some y`, i.e. some stage supplies {lean}`y`. -/
theorem mem_bitChainOracle_iff {σs : ℕ → List Bool} (hpref : ∀ s, σs s <+: σs (s + 1))
    {x y : ℕ} :
    y ∈ bitChainOracle σs x ↔ ∃ s, Code.bitAnswers (σs s) x = some y := by
  have hle : ∀ {m n}, m ≤ n → σs m <+: σs n := by
    intro m n h
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hpref _)
  exact Nat.rfindOpt_mono fun {a m n} hmn hm => by
    obtain ⟨b, hb, rfl⟩ := Code.bitAnswers_eq_some_iff.1 hm
    exact (Code.bitAnswers_of_prefix (hle hmn) (List.getElem?_eq_some_iff.1 hb).1).trans hm

/-- *Totality of the partial stage-union oracle.* {lean}`bitChainOracle σs` has total domain
{name}`Set.univ` iff every coordinate is covered at some stage. -/
theorem dom_bitChainOracle_eq_univ_iff {σs : ℕ → List Bool} :
    PFun.Dom (bitChainOracle σs) = Set.univ ↔ ∀ x, ∃ s, x < (σs s).length := by
  simp only [Set.eq_univ_iff_forall, PFun.Dom, Set.mem_ofPred_eq, dom_bitChainOracle_iff]

/-- *Coherence and totality identify {lean}`bitChainOracle σs` with {lean}`(bitLimit σs).oracle`.*
-/
theorem bitChainOracle_eq_oracle_bitLimit {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length) :
    bitChainOracle σs = (bitLimit σs).oracle := by
  ext x y
  rw [mem_bitChainOracle_iff hpref]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨b, hb, rfl⟩ := Code.bitAnswers_eq_some_iff.1 hs
    rw [(extendsBits_bitLimit hpref s).oracle_eq_some_toNat hb]
    exact Part.mem_some _
  · intro hy
    obtain ⟨s, hs⟩ := hcovers x
    have hget := List.getElem?_eq_getElem hs
    rw [(extendsBits_bitLimit hpref s).oracle_eq_some_toNat hget, Part.mem_some_iff] at hy
    exact ⟨s, hy ▸ Code.bitAnswers_of_lt hs⟩

/-- *Uniqueness of the limit set.* Along a prefix-monotone chain covering every coordinate, a set
{lean}`A` extends $`\sigma s(s)` for every $`s` if and only if {lean}`A = bitLimit σs`. -/
theorem forall_extendsBits_iff_eq_bitLimit {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length) {A : Set ℕ} :
    (∀ s, A.ExtendsBits (σs s)) ↔ A = bitLimit σs := by
  refine ⟨fun hA => Set.ext fun x => ?_, fun h => h ▸ extendsBits_bitLimit hpref⟩
  obtain ⟨s, hs⟩ := hcovers x
  have hget := List.getElem?_eq_getElem hs
  exact (hA s hget).trans (extendsBits_bitLimit hpref s hget).symm

/-- Along a prefix-monotone chain covering every coordinate, {lean}`bitLimit σs` is the unique set
in {lean}`Set ℕ` extending every stage. -/
theorem existsUnique_extendsBits {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length) :
    ∃! A : Set ℕ, ∀ s, A.ExtendsBits (σs s) :=
  ⟨bitLimit σs, extendsBits_bitLimit hpref,
    fun _ hA => (forall_extendsBits_iff_eq_bitLimit hpref hcovers).1 hA⟩

/-- *Oracle-computability of {name}`bitChainOracle`.* If {lean}`σs : ℕ → List Bool` is computable in
{lean}`O`, then {lean}`bitChainOracle σs` is recursive in {lean}`O`. -/
theorem recursiveIn_bitChainOracle {O : Set (ℕ →. ℕ)} {σs : ℕ → List Bool}
    (hσs : ComputableIn O σs) : RecursiveIn O (bitChainOracle σs) :=
  RecursiveIn.rfindOpt <|
    Code.primrec₂_bitAnswers.computableIn.comp
      ((hσs.comp ComputableIn.snd).pair ComputableIn.fst)

/-- *Computing the limit characteristic function from the stages.* If a prefix-monotone covering
sequence {lean}`σs : ℕ → List Bool` is computable in {lean}`O`, then the characteristic function of
{lean}`bitLimit σs` is computable in {lean}`O`: search for the first stage $`s` covering $`x` and
read its bit. -/
theorem computableIn_indicator_bitLimit {O : Set (ℕ →. ℕ)} {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length)
    (hσs : ComputableIn O σs) :
    ComputableIn O ((bitLimit σs).indicator 1 : ℕ → ℕ) :=
  (recursiveIn_bitChainOracle hσs).of_eq fun x =>
    (congrFun (bitChainOracle_eq_oracle_bitLimit hpref hcovers) x).trans
      ((bitLimit σs).oracle_apply x)

/-- *Turing reducibility of {lean}`bitLimit σs`.* If a prefix-monotone covering sequence {lean}`σs`
is computable in {lean}`({g} : Set (ℕ →. ℕ))`, then {lean}`(bitLimit σs).oracle` is Turing reducible
to {lean}`g`. -/
theorem turingReducible_bitLimit_of_computableIn {g : ℕ →. ℕ} {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length)
    (hσs : ComputableIn {g} σs) :
    TuringReducible (bitLimit σs).oracle g :=
  ((bitLimit σs).turingReducible_iff_computableIn_indicator g).2
    (computableIn_indicator_bitLimit hpref hcovers hσs)

end TauCeti
