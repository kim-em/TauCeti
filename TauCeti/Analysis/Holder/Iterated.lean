/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Jet.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded $`C^{k,\alpha}` maps of every order

This file constructs, for every $`k : \mathbb{N}`, the normed space $`C_b^{k,\alpha}(E, F)` of
$`C^k` maps whose iterated Fréchet derivatives through order $`k` are bounded and whose $`k`-th
iterated derivative is globally $`\alpha`-Hölder, and proves that it is Banach when the codomain is
Banach. Its norm is

$`\|f\| = \sum_{i \le k} \|D^i f\|_{\infty} + [D^k f]_{\alpha}`,

where $`D^i f = \operatorname{iteratedFDeriv}(\mathbb{R}, i, f)` and the suprema use the operator
norm of continuous multilinear maps. These are the spatial trace spaces of parabolic Schauder
theory, and the targets of Schauder estimates of arbitrary order.

An element is represented by its family of iterated derivative fields: bounded continuous fields
bounded continuous maps from $`E` to the continuous $`\mathbb{R}`-multilinear maps from $`E^i` to
$`F` for $`i < k` and a bounded Hölder field of order $`k`, subject to the condition that each field
is the Fréchet derivative of the previous one, curried on the left. This is exactly the condition
that the family is a Taylor series up to order $`k` for its order-zero field, so the fields are the
iterated derivatives of the underlying function. The conditions are closed under uniform
convergence, which gives completeness. The fields form an element of the jet space
{name}`TauCeti.CkHolderJet` with field domain $`E`, shared with
{name (scope := "TauCeti.Analysis.Holder.OpenSet.Basic")}`TauCeti.CkHolderSpaceOn`.

## Main declarations

* {forward}`TauCeti.CkHolderSpace` with parameters k, α, E, F: bounded $`C^k` maps with bounded
  derivatives through order $`k` and globally $`\alpha`-Hölder $`k`-th derivative.
* {forward}`TauCeti.CkHolderSpace.iteratedFDeriv`: the bounded continuous $`i`-th derivative field
  for $`i \le k`; {forward}`TauCeti.CkHolderSpace.coe_iteratedFDeriv` identifies it with Mathlib's
  {name}`iteratedFDeriv`.
* {forward}`TauCeti.CkHolderSpace.contDiff` and
  {forward}`TauCeti.CkHolderSpace.memHolder_iteratedFDeriv`: the regularity of an element;
  {forward}`TauCeti.CkHolderSpace.ofContDiff` is the converse constructor.
* {forward}`TauCeti.CkHolderSpace.exists_coe_eq_of_contDiff`: for $`\alpha \le 1`, a $`C^{k+1}` map
  with bounded derivatives through order $`k + 1` is a bounded $`C^{k,\alpha}` map.
* {forward}`TauCeti.CkHolderSpace.norm_eq`: the norm is the sum of the supremum norms of the
  derivatives through order $`k` and the $`\alpha`-Hölder seminorm of the $`k`-th derivative.
* {forward}`TauCeti.CkHolderSpace.norm_le_of_norm_iteratedFDeriv_le_of_holderWith`: the norm is
  controlled by uniform bounds on the derivatives and a Hölder constant of the $`k`-th derivative.
* {forward}`TauCeti.CkHolderSpace.toBoundedContinuousFunction` and
  {forward}`TauCeti.CkHolderSpace.fderivBCF`: the underlying function and its curried derivative as
  bounded continuous fields, with the supremum norms of the derivative fields of orders zero and
  one; and {forward}`TauCeti.CkHolderSpace.toBoundedContinuousFunctionCLM`, the first as a
  continuous linear map of operator norm at most one.
* {forward}`TauCeti.CkHolderSpace.norm_fderiv_le_iteratedFDeriv_one`,
  {forward}`TauCeti.CkHolderSpace.norm_fderiv_fderiv_le_iteratedFDeriv_two` and
  {forward}`TauCeti.CkHolderSpace.holderWith_fderiv_fderiv`: bounds on the curried derivatives $`Df`
  and $`D(Df)` by the derivative fields, and the Hölder bound on $`D(Df)` for $`k = 2`.
* {forward}`TauCeti.CkHolderSpace.iteratedFDerivL` and
  {forward}`TauCeti.CkHolderSpace.iteratedFDerivHolderL`: the derivative fields as continuous linear
  maps; the second has operator norm at most one.
* {forward}`TauCeti.CkHolderSpace.holderWith`: for $`\alpha \le 1`, an element is itself globally
  $`\alpha`-Hölder.
* {forward}`TauCeti.CkHolderSpace.fderivL`: the derivative $`C^{k+1,\alpha} \to C^{k,\alpha}` with
  values in {forward_lean (ns := TauCeti.CkHolderSpace)}`E →L[ℝ] F`, of operator norm at most one.
* {forward}`TauCeti.CkHolderSpace.iteratedFDeriv_fderivL`: the derivative fields of
  {forward_lean (ns := TauCeti.CkHolderSpace)}`fderivL f` are those of $`f` of positive order, with
  the last variable separated.
* {forward}`TauCeti.CkHolderSpace.instCompleteSpace`: completeness when the codomain is complete.
* {forward}`TauCeti.supportedCkHolderSubmodule`: the elements vanishing off a set $`s`; it is closed
  ({forward}`TauCeti.isClosed_supportedCkHolderSubmodule`), hence complete for a complete codomain,
  and its elements have compact support when $`s` is compact
  ({forward}`TauCeti.hasCompactSupport_of_mem_supportedCkHolderSubmodule`).

## References

D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
Section 4.1; A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_,
Chapter 0.
-/

public section

noncomputable section

namespace TauCeti

open scoped NNReal BoundedContinuousFunction

universe u v

variable (k : ℕ) (α : ℝ≥0) (E : Type u) (F : Type v)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Shortcut instance for bounded continuous fields of {lean}`n`-multilinear maps. Without it,
instance search for the module structure of $`\mathcal{l}^1` products of these fields indexed by the
order {lean}`n` exceeds the default synthesis depth. It is local so that the instance path for these
fields is unchanged outside this file, and no public statement below mentions it: only definition
bodies and proofs use it. -/
local instance CkHolderSpace.instNormedAddCommGroupBoundedContinuousFunction (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance

/-- The space of bounded $`C^k` maps whose iterated Fréchet derivatives through order {lean}`k` are
bounded and whose {lean}`k`-th iterated derivative is globally {lean}`α`-Hölder. Its norm is

$`\sum_{i \le k} \|D^i f\|_{\infty} + [D^k f]_{\alpha}`.
-/
-- The module system requires exposure while the declarations below construct and project through
-- this graph alias. The final `irreducible` attribute restores the abstraction boundary.
@[expose] def CkHolderSpace : Type _ :=
  let graph : Submodule ℝ (CkHolderJet k α E E F) :=
    { carrier := {J | ∀ (j : Fin k) (x : E),
        HasFDerivAt (CkHolderJet.fieldL j.castSucc J : E → E [×j]→L[ℝ] F)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
            (CkHolderJet.fieldL j.succ J x)) x}
      zero_mem' := fun j x ↦ by
        simp only [map_zero, FunLike.coe_zero, Pi.zero_apply]
        exact hasFDerivAt_const (x := x) (c := (0 : E [×j]→L[ℝ] F))
      add_mem' := fun {J K} hJ hK j x ↦ by
        simp only [Set.mem_ofPred_eq, map_add, FunLike.coe_add,
          Pi.add_apply] at hJ hK ⊢
        exact (hJ j x).add (hK j x)
      smul_mem' := fun c {J} hJ j x ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, FunLike.coe_smul, Pi.smul_apply] at hJ ⊢
        exact (hJ j x).const_smul c }
  graph

namespace CkHolderSpace

open CkHolderJet

variable {k α E F}

/-- The derivative identities of a jet: each field below order {lean}`k` has the next field, curried
on the left, as its Fréchet derivative. -/
private def IsJetGraph (J : CkHolderJet k α E E F) : Prop :=
  ∀ (j : Fin k) (x : E), HasFDerivAt (fieldL j.castSucc J : E → E [×j]→L[ℝ] F)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (fieldL j.succ J x)) x

/-- Elements are the jets satisfying the derivative identities. This is the identity map: the
carrier of {name}`CkHolderSpace` is the set of jets satisfying {name}`IsJetGraph`. Besides this map,
the carrier is unfolded only by {forward}`TauCeti.CkHolderSpace.toJetL`, the two norm instances,
{forward}`TauCeti.CkHolderSpace.norm_toJet` and {forward}`instCompleteSpace`, which use that it is a
submodule of the jet space. -/
private def equivSubtype :
    CkHolderSpace k α E F ≃ {J : CkHolderJet k α E E F // IsJetGraph J} :=
  Equiv.refl _

/-- The underlying jet of an element. -/
private def toJet (f : CkHolderSpace k α E F) : CkHolderJet k α E E F := (equivSubtype f).val

/-- An element from a jet satisfying the derivative identities. -/
private def mk (J : CkHolderJet k α E E F) (hJ : IsJetGraph J) : CkHolderSpace k α E F :=
  equivSubtype.symm ⟨J, hJ⟩

private theorem toJet_injective : Function.Injective (toJet (k := k) (α := α) (E := E) (F := F)) :=
  fun _ _ h ↦ equivSubtype.injective (Subtype.ext h)

private theorem toJet_mk (J : CkHolderJet k α E E F) (hJ) : toJet (mk J hJ) = J := by
  rw [toJet, mk, Equiv.apply_symm_apply]

private theorem hasFDerivAt_fieldL (f : CkHolderSpace k α E F) (j : Fin k) (x : E) :
    HasFDerivAt (fieldL j.castSucc (toJet f) : E → E [×j]→L[ℝ] F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
        (fieldL j.succ (toJet f) x)) x :=
  (equivSubtype f).property j x

/-- The $`C^{k,\alpha}` norm makes the space of bounded $`C^{k,\alpha}` maps a normed additive
group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (CkHolderSpace k α E F) := by
  unfold CkHolderSpace
  infer_instance

/-- The space of bounded $`C^{k,\alpha}` maps is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (CkHolderSpace k α E F) := by
  unfold CkHolderSpace
  infer_instance

private theorem norm_toJet (f : CkHolderSpace k α E F) : ‖toJet f‖ = ‖f‖ :=
  Submodule.norm_coe f

/-- The underlying jet, as a continuous linear map: the inclusion of the submodule
{name}`CkHolderSpace` into the jet space. -/
private def toJetL : CkHolderSpace k α E F →L[ℝ] CkHolderJet k α E E F := by
  unfold CkHolderSpace
  exact Submodule.subtypeL _

/-- The inclusion {name}`toJetL` is {name}`toJet`; both are the coercion of the submodule. -/
private theorem toJetL_apply (f : CkHolderSpace k α E F) : toJetL f = toJet f :=
  rfl

/-- The bounded continuous {lean}`i`-th derivative field of a bounded $`C^{k,\alpha}` map, for
$`i \le k`. It agrees with Mathlib's {name}`iteratedFDeriv` by
{forward}`CkHolderSpace.iteratedFDeriv_eq`. -/
def iteratedFDeriv (f : CkHolderSpace k α E F) (i : Fin (k + 1)) : E →ᵇ (E [×i]→L[ℝ] F) :=
  fieldL i (toJet f)

/-- The {lean}`k`-th derivative field of a bounded $`C^{k,\alpha}` map, as an element of the bounded
Hölder space. -/
def iteratedFDerivHolder (f : CkHolderSpace k α E F) : HolderSpace α E (E [×k]→L[ℝ] F) :=
  holderFieldL (toJet f)

/-- The underlying function of a bounded $`C^{k,\alpha}` map: its order-zero derivative field,
evaluated on the empty tuple. Use the coercion {lean}`⇑f` instead. -/
def toFun (f : CkHolderSpace k α E F) (x : E) : F :=
  (f.iteratedFDeriv ⟨0, k.succ_pos⟩ x).curry0

/-- The formal Taylor series recorded by an element, truncated after order {lean}`k`. -/
private def series (f : CkHolderSpace k α E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m ↦ if h : m < k + 1 then f.iteratedFDeriv ⟨m, h⟩ x else 0

private theorem series_of_lt (f : CkHolderSpace k α E F) (x : E) {m : ℕ} (h : m < k + 1) :
    series f x m = f.iteratedFDeriv ⟨m, h⟩ x := by
  simp [series, h]

/-- The recorded derivative fields form a Taylor series up to order {lean}`k` for the underlying
function. -/
private theorem hasFTaylorSeriesUpTo (f : CkHolderSpace k α E F) :
    HasFTaylorSeriesUpTo k f.toFun (series f) where
  zero_eq x := by
    rw [series_of_lt f x k.succ_pos, toFun]
  fderiv m hm x := by
    have hmk : m < k := by exact_mod_cast hm
    have hfun : (fun y ↦ series f y m) = (fieldL (⟨m, hmk⟩ : Fin k).castSucc (toJet f) : _) :=
      funext fun y ↦ series_of_lt f y (by omega)
    rw [hfun, series_of_lt f x (by omega)]
    refine (hasFDerivAt_fieldL f ⟨m, hmk⟩ x).congr_fderiv ?_
    ext v w
    rw [continuousMultilinearCurryLeftEquiv_apply, ContinuousMultilinearMap.curryLeft_apply,
      iteratedFDeriv]
    -- `(⟨m, hmk⟩ : Fin k).succ` is `⟨m + 1, _⟩` by definition.
    rfl
  cont m hm := by
    have hmk : m < k + 1 := by
      have : m ≤ k := by exact_mod_cast hm
      omega
    have hfun : (fun y ↦ series f y m) = (f.iteratedFDeriv ⟨m, hmk⟩ : _) :=
      funext fun y ↦ series_of_lt f y hmk
    rw [hfun]
    exact (f.iteratedFDeriv ⟨m, hmk⟩).continuous

private theorem iteratedFDeriv_toFun (f : CkHolderSpace k α E F) (i : Fin (k + 1)) (x : E) :
    _root_.iteratedFDeriv ℝ i f.toFun x = f.iteratedFDeriv i x := by
  rw [← (hasFTaylorSeriesUpTo f).eq_iteratedFDeriv (by exact_mod_cast i.is_le) x,
    series_of_lt f x i.isLt]

/-- A bounded $`C^{k,\alpha}` map is determined by its underlying function. -/
theorem toFun_injective : Function.Injective (toFun (k := k) (α := α) (E := E) (F := F)) := by
  intro f g hfg
  have hfield : ∀ i, f.iteratedFDeriv i = g.iteratedFDeriv i := fun i ↦ by
    ext1 x
    rw [← iteratedFDeriv_toFun, ← iteratedFDeriv_toFun, hfg]
  exact toJet_injective (CkHolderJet.ext fun i ↦ by simpa only [iteratedFDeriv] using hfield i)

/-- A bounded $`C^{k,\alpha}` map is coerced to its underlying function. -/
instance instFunLike : FunLike (CkHolderSpace k α E F) E F where
  coe := toFun
  coe_injective := toFun_injective

/-- {lean}`CkHolderSpace.toFun f` is equal to the coercion {lean}`⇑f` of {lean}`f` to a function. -/
@[simp]
theorem toFun_eq_coe (f : CkHolderSpace k α E F) : f.toFun = ⇑f :=
  (rfl)

/-- Two bounded $`C^{k,\alpha}` maps are equal when their underlying functions agree pointwise. -/
@[ext]
theorem ext {f g : CkHolderSpace k α E F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The recorded derivative fields are the iterated Fréchet derivatives of the underlying
function. -/
theorem iteratedFDeriv_eq (f : CkHolderSpace k α E F) (i : Fin (k + 1)) (x : E) :
    _root_.iteratedFDeriv ℝ i f x = f.iteratedFDeriv i x :=
  iteratedFDeriv_toFun f i x

/-- The {lean}`i`-th derivative field is Mathlib's {name}`iteratedFDeriv` of the underlying
function. -/
@[simp]
theorem coe_iteratedFDeriv (f : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    ⇑(f.iteratedFDeriv i) = _root_.iteratedFDeriv ℝ i f :=
  funext fun x ↦ (iteratedFDeriv_eq f i x).symm

/-- A bounded $`C^{k,\alpha}` map is {lean}`k` times continuously differentiable. -/
theorem contDiff (f : CkHolderSpace k α E F) : ContDiff ℝ k f :=
  (hasFTaylorSeriesUpTo f).contDiff

/-- The Hölder field, as a bounded continuous field, is the derivative field of order {lean}`k`. -/
@[simp]
theorem toBoundedContinuousFunction_iteratedFDerivHolder (f : CkHolderSpace k α E F) :
    f.iteratedFDerivHolder.toBoundedContinuousFunction = f.iteratedFDeriv (Fin.last k) := by
  rw [iteratedFDeriv, iteratedFDerivHolder, toBoundedContinuousFunction_holderFieldL]

/-- The Hölder field records the {lean}`k`-th iterated Fréchet derivative. -/
theorem iteratedFDerivHolder_apply (f : CkHolderSpace k α E F) (x : E) :
    f.iteratedFDerivHolder x = _root_.iteratedFDeriv ℝ k f x := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_iteratedFDerivHolder]
  exact (iteratedFDeriv_eq f (Fin.last k) x).symm

/-- The Hölder field is Mathlib's {lean}`k`-th {name}`iteratedFDeriv` of the underlying function. -/
@[simp]
theorem coe_iteratedFDerivHolder (f : CkHolderSpace k α E F) :
    (f.iteratedFDerivHolder : E → E [×k]→L[ℝ] F) = _root_.iteratedFDeriv ℝ k f :=
  funext (iteratedFDerivHolder_apply f)

/-- The {lean}`k`-th iterated Fréchet derivative of a bounded $`C^{k,\alpha}` map is globally
{lean}`α`-Hölder. -/
theorem memHolder_iteratedFDeriv (f : CkHolderSpace k α E F) :
    MemHolder α (_root_.iteratedFDeriv ℝ k f) := by
  rw [← coe_iteratedFDerivHolder, ← HolderSpace.coe_toBoundedContinuousFunction]
  exact f.iteratedFDerivHolder.memHolder

/-- The $`C^{k,\alpha}` norm is the sum of the supremum norms of the iterated derivatives through
order {lean}`k` and the {lean}`α`-Hölder seminorm of the {lean}`k`-th iterated derivative. -/
theorem norm_eq (f : CkHolderSpace k α E F) :
    ‖f‖ = ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ +
      nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) := by
  rw [← norm_toJet, CkHolderJet.norm_eq, ← coe_iteratedFDerivHolder,
    ← HolderSpace.coe_toBoundedContinuousFunction, toBoundedContinuousFunction_iteratedFDerivHolder]
  simp only [iteratedFDeriv]

/-- The supremum norm of each iterated derivative field is controlled by the $`C^{k,\alpha}` norm.
-/
theorem norm_iteratedFDeriv_le (f : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    ‖f.iteratedFDeriv i‖ ≤ ‖f‖ := by
  rw [norm_eq]
  exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (f.iteratedFDeriv j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))

/-- Each iterated derivative through order {lean}`k` is pointwise controlled by the $`C^{k,\alpha}`
norm. -/
theorem norm_iteratedFDeriv_apply_le (f : CkHolderSpace k α E F) {i : ℕ} (hi : i ≤ k) (x : E) :
    ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ ‖f‖ := by
  rw [iteratedFDeriv_eq f ⟨i, Nat.lt_succ_of_le hi⟩]
  exact ((f.iteratedFDeriv _).norm_coe_le_norm x).trans (norm_iteratedFDeriv_le f _)

/-- The values of a bounded $`C^{k,\alpha}` map are controlled by its $`C^{k,\alpha}` norm. -/
theorem norm_apply_le (f : CkHolderSpace k α E F) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  simpa using norm_iteratedFDeriv_apply_le f (Nat.zero_le k) x

/-- The {lean}`α`-Hölder seminorm of the {lean}`k`-th iterated derivative is controlled by the
$`C^{k,\alpha}` norm. -/
theorem nnHolderNorm_iteratedFDeriv_le (f : CkHolderSpace k α E F) :
    (nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) : ℝ) ≤ ‖f‖ := by
  rw [norm_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)

/-- Every derivative field through order {lean}`k` is globally {lean}`α`-Hölder when
$`\alpha \le 1`. Lower fields are controlled by their supremum norm and the bound on their next
derivative. -/
theorem holderWith_iteratedFDeriv_of_le (f : CkHolderSpace k α E F) (hα : α ≤ 1)
    {j : ℕ} (hj : j ≤ k) :
    HolderWith (3 * ‖f‖₊) α (_root_.iteratedFDeriv ℝ j f) := by
  rcases hj.eq_or_lt with rfl | hj
  · exact f.memHolder_iteratedFDeriv.holderWith.mono (by
      exact_mod_cast (f.nnHolderNorm_iteratedFDeriv_le.trans
        (by nlinarith [norm_nonneg f] : ‖f‖ ≤ 3 * ‖f‖)))
  · have h := holderOnWith_univ.mp
      (f.contDiff.contDiffOn.holderOnWith_iteratedFDeriv_of_lt isOpen_univ (convex_univ)
        (M := ‖f‖₊) (L := ‖f‖₊) hj hα (fun x _ ↦ f.norm_iteratedFDeriv_apply_le hj.le x)
        (fun x _ ↦ f.norm_iteratedFDeriv_apply_le hj x))
    convert h using 1; ring

/-- A bounded $`C^{k,\alpha}` map is itself globally {lean}`α`-Hölder, with constant $`3 \|f\|`,
when $`\alpha \le 1`. -/
theorem holderWith (f : CkHolderSpace k α E F) (hα : α ≤ 1) : HolderWith (3 * ‖f‖₊) α f := by
  have h := f.holderWith_iteratedFDeriv_of_le hα (Nat.zero_le k)
  rw [iteratedFDeriv_zero_eq_comp] at h
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.holderWith_comp_iff.mp h

/-- The $`C^{k,\alpha}` norm is at most {lean}`(k + 1) * M + K` when every derivative through order
{lean}`k` is bounded by {lean}`M` and the {lean}`k`-th derivative is {lean}`α`-Hölder with constant
{lean}`K`. -/
theorem norm_le_of_norm_iteratedFDeriv_le_of_holderWith {f : CkHolderSpace k α E F} {M : ℝ}
    {K : ℝ≥0} (hM : ∀ i ≤ k, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ M)
    (hK : HolderWith K α (_root_.iteratedFDeriv ℝ k f)) : ‖f‖ ≤ (k + 1) * M + K := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 k.zero_le 0)
  rw [norm_eq]
  gcongr
  · calc ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ ≤ ∑ _i : Fin (k + 1), M :=
          Finset.sum_le_sum fun i _ ↦ (BoundedContinuousFunction.norm_le hM0).2 fun x ↦ by
            rw [← iteratedFDeriv_eq]
            exact hM i (Nat.lt_succ_iff.1 i.isLt) x
      _ = (k + 1) * M := by simp
  · exact_mod_cast hK.nnholderNorm_le

/-- The values of a bounded $`C^{k,\alpha}` map are controlled by the supremum norm of its
order-zero field. -/
theorem norm_apply_le_iteratedFDeriv_zero (f : CkHolderSpace k α E F) (x : E) :
    ‖f x‖ ≤ ‖f.iteratedFDeriv 0‖ := by
  calc ‖f x‖ = ‖f.iteratedFDeriv 0 x‖ := by
        rw [← iteratedFDeriv_eq, Fin.val_zero, norm_iteratedFDeriv_zero]
    _ ≤ _ := (f.iteratedFDeriv 0).norm_coe_le_norm x

/-- The first derivative of a bounded $`C^{k+1,\alpha}` map is controlled by the supremum norm of
its first derivative field. -/
theorem norm_fderiv_le_iteratedFDeriv_one (f : CkHolderSpace (k + 1) α E F) (x : E) :
    ‖fderiv ℝ f x‖ ≤ ‖f.iteratedFDeriv 1‖ := by
  calc ‖fderiv ℝ f x‖ = ‖f.iteratedFDeriv 1 x‖ := by
        rw [← iteratedFDeriv_eq, Fin.val_one, norm_iteratedFDeriv_one]
    _ ≤ _ := (f.iteratedFDeriv 1).norm_coe_le_norm x

/-- The curried second derivative of a bounded $`C^{k+2,\alpha}` map is controlled by the supremum
norm of its second derivative field. -/
theorem norm_fderiv_fderiv_le_iteratedFDeriv_two (f : CkHolderSpace (k + 2) α E F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖f.iteratedFDeriv 2‖ := by
  calc ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖f.iteratedFDeriv 2 x‖ := by
        rw [← iteratedFDeriv_eq, Fin.val_two, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    _ ≤ _ := (f.iteratedFDeriv 2).norm_coe_le_norm x

/-- The derivative of a bounded $`C^{k+1,\alpha}` map is {lean}`k` times continuously
differentiable. -/
theorem contDiff_fderiv (f : CkHolderSpace (k + 1) α E F) : ContDiff ℝ k (fderiv ℝ f) :=
  f.contDiff.fderiv_right (by norm_cast)

/-- The curried second derivative of a bounded $`C^{2,\alpha}` map is {lean}`α`-Hölder with the
Hölder seminorm of $`D^2f`. -/
theorem holderWith_fderiv_fderiv (f : CkHolderSpace 2 α E F) :
    HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f)) α (fderiv ℝ (fderiv ℝ f)) := by
  have he : (fun x ↦ continuousMultilinearCurryFin2 ℝ E F (_root_.iteratedFDeriv ℝ 2 f x)) =
      fderiv ℝ (fderiv ℝ f) :=
    funext fun x ↦ continuousMultilinearCurryFin2_iteratedFDeriv_two _ x
  simpa [Function.comp_def, he] using
    (continuousMultilinearCurryFin2 ℝ E F).isometry.lipschitzWith.holderWith.comp
      f.memHolder_iteratedFDeriv.holderWith

/-- The underlying function of a bounded $`C^{k,\alpha}` map, as a bounded continuous function. -/
def toBoundedContinuousFunction (f : CkHolderSpace k α E F) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup f f.contDiff.continuous ‖f‖ f.norm_apply_le

@[simp]
theorem coe_toBoundedContinuousFunction (f : CkHolderSpace k α E F) :
    ⇑f.toBoundedContinuousFunction = f :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup ..

/-- The underlying bounded continuous function has norm at most the $`C^{k,\alpha}` norm. -/
theorem norm_toBoundedContinuousFunction_le (f : CkHolderSpace k α E F) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _

/-- A $`C^{k,\alpha}` map is determined by its underlying bounded continuous function. -/
theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : CkHolderSpace k α E F → E →ᵇ F) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- The supremum norm of the underlying function is that of the order-zero derivative field. -/
theorem norm_toBoundedContinuousFunction (f : CkHolderSpace k α E F) :
    ‖f.toBoundedContinuousFunction‖ = ‖f.iteratedFDeriv 0‖ := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm,
    BoundedContinuousFunction.norm_eq_iSup_norm (f.iteratedFDeriv 0),
    coe_toBoundedContinuousFunction]
  congr 1 with x
  rw [← iteratedFDeriv_eq, Fin.val_zero, norm_iteratedFDeriv_zero]

/-- The derivative of a bounded $`C^{k+1,\alpha}` map, in curried form, as a bounded continuous
field. -/
def fderivBCF (f : CkHolderSpace (k + 1) α E F) : E →ᵇ (E →L[ℝ] F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ f)
    (f.contDiff.continuous_fderiv (by simp)) ‖f‖ fun x ↦ by
      simpa using f.norm_iteratedFDeriv_apply_le (i := 1) (by omega) x

@[simp]
theorem coe_fderivBCF (f : CkHolderSpace (k + 1) α E F) : ⇑f.fderivBCF = fderiv ℝ f :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup ..

/-- The supremum norm of the curried derivative is that of the first derivative field. -/
theorem norm_fderivBCF (f : CkHolderSpace (k + 1) α E F) :
    ‖f.fderivBCF‖ = ‖f.iteratedFDeriv 1‖ := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm,
    BoundedContinuousFunction.norm_eq_iSup_norm (f.iteratedFDeriv 1), coe_fderivBCF]
  congr 1 with x
  rw [← iteratedFDeriv_eq, Fin.val_one, norm_iteratedFDeriv_one]

/-- The derivative field {name}`fderivBCF` is the Fréchet derivative of a bounded $`C^{k+1,\alpha}`
map. -/
theorem hasFDerivAt (f : CkHolderSpace (k + 1) α E F) (x : E) :
    HasFDerivAt f (f.fderivBCF x) x := by
  rw [coe_fderivBCF]
  exact ((f.contDiff.differentiable (by simp)) x).hasFDerivAt

/-- A bounded $`C^{k+1,\alpha}` map is Lipschitz, with the supremum norm of its first derivative
field as Lipschitz constant. -/
theorem lipschitzWith (f : CkHolderSpace (k + 1) α E F) :
    LipschitzWith ‖f.iteratedFDeriv 1‖₊ f :=
  lipschitzWith_of_nnNorm_fderiv_le (f.contDiff.differentiable (by simp))
    f.norm_fderiv_le_iteratedFDeriv_one

/-- The {lean}`i`-th derivative field, as a continuous linear map to bounded continuous fields. It
is bounded by the $`C^{k,\alpha}` norm pointwise, by {name}`CkHolderSpace.norm_iteratedFDeriv_le`.
-/
-- No operator-norm bound is stated: outside this file, without the local shortcut instances,
-- instance search for the operator norm on this space of continuous linear maps exceeds the
-- default synthesis limits, so such a statement could only be used here.
def iteratedFDerivL (i : Fin (k + 1)) :
    CkHolderSpace k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
  (fieldL i).comp toJetL

/-- The linear map {name}`iteratedFDerivL` applied to {lean}`i` sends a map to its {lean}`i`-th
derivative field. -/
@[simp]
theorem iteratedFDerivL_apply (i : Fin (k + 1)) (f : CkHolderSpace k α E F) :
    iteratedFDerivL i f = f.iteratedFDeriv i := by
  rw [iteratedFDerivL, ContinuousLinearMap.comp_apply, toJetL_apply, iteratedFDeriv]

/-- The {lean}`k`-th derivative field, as a continuous linear map to the bounded Hölder space. -/
def iteratedFDerivHolderL : CkHolderSpace k α E F →L[ℝ] HolderSpace α E (E [×k]→L[ℝ] F) :=
  holderFieldL.comp toJetL

/-- The linear map {name}`iteratedFDerivHolderL` sends a map to its {lean}`k`-th derivative field in
the bounded Hölder space. -/
@[simp]
theorem iteratedFDerivHolderL_apply (f : CkHolderSpace k α E F) :
    iteratedFDerivHolderL f = f.iteratedFDerivHolder := by
  rw [iteratedFDerivHolderL, ContinuousLinearMap.comp_apply, toJetL_apply, iteratedFDerivHolder]

/-- The Hölder-space norm of the {lean}`k`-th derivative field is controlled by the $`C^{k,\alpha}`
norm. -/
theorem norm_iteratedFDerivHolder_le (f : CkHolderSpace k α E F) :
    ‖f.iteratedFDerivHolder‖ ≤ ‖f‖ := by
  rw [← norm_toJet, WithLp.prod_norm_eq_of_L1, iteratedFDerivHolder, holderFieldL_apply]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- The {lean}`k`-th derivative map to the bounded Hölder space has operator norm at most one. -/
theorem norm_iteratedFDerivHolderL_le_one :
    ‖iteratedFDerivHolderL (k := k) (α := α) (E := E) (F := F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [iteratedFDerivHolderL_apply, one_mul]
    exact norm_iteratedFDerivHolder_le f

/-- Each derivative field of the zero map is zero. -/
@[simp]
theorem iteratedFDeriv_zero (i : Fin (k + 1)) :
    (0 : CkHolderSpace k α E F).iteratedFDeriv i = 0 := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL (α := α) (E := E) (F := F) i).map_zero

/-- Each derivative field is additive. -/
@[simp]
theorem iteratedFDeriv_add (f g : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    (f + g).iteratedFDeriv i = f.iteratedFDeriv i + g.iteratedFDeriv i := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL i).map_add f g

/-- Each derivative field commutes with scalar multiplication. -/
@[simp]
theorem iteratedFDeriv_smul (c : ℝ) (f : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    (c • f).iteratedFDeriv i = c • f.iteratedFDeriv i := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL i).map_smul c f

/-- The {lean}`k`-th derivative field of the zero map, in the bounded Hölder space, is zero. -/
@[simp]
theorem iteratedFDerivHolder_zero : (0 : CkHolderSpace k α E F).iteratedFDerivHolder = 0 := by
  simpa only [iteratedFDerivHolderL_apply] using
    (iteratedFDerivHolderL (k := k) (α := α) (E := E) (F := F)).map_zero

/-- The {lean}`k`-th derivative field, in the bounded Hölder space, is additive. -/
@[simp]
theorem iteratedFDerivHolder_add (f g : CkHolderSpace k α E F) :
    (f + g).iteratedFDerivHolder = f.iteratedFDerivHolder + g.iteratedFDerivHolder := by
  simpa only [iteratedFDerivHolderL_apply] using iteratedFDerivHolderL.map_add f g

/-- The {lean}`k`-th derivative field, in the bounded Hölder space, commutes with scalar
multiplication. -/
@[simp]
theorem iteratedFDerivHolder_smul (c : ℝ) (f : CkHolderSpace k α E F) :
    (c • f).iteratedFDerivHolder = c • f.iteratedFDerivHolder := by
  simpa only [iteratedFDerivHolderL_apply] using iteratedFDerivHolderL.map_smul c f

/-- The underlying function of the zero map is zero. -/
@[simp]
theorem coe_zero : ⇑(0 : CkHolderSpace k α E F) = 0 := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_zero, Pi.zero_apply,
    FunLike.coe_zero]
  simp

/-- The underlying function of a sum is the sum of the underlying functions. -/
@[simp]
theorem coe_add (f g : CkHolderSpace k α E F) : ⇑(f + g) = f + g := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_add, Pi.add_apply,
    _root_.add_apply]
  simp

/-- The underlying function of a scalar multiple is the scalar multiple of the underlying
function. -/
@[simp]
theorem coe_smul (c : ℝ) (f : CkHolderSpace k α E F) : ⇑(c • f) = c • ⇑f := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_smul, Pi.smul_apply,
    _root_.smul_apply]
  simp

/-- The underlying function of a negation is the negation of the underlying function. -/
@[simp]
theorem coe_neg (f : CkHolderSpace k α E F) : ⇑(-f) = -⇑f := by
  rw [← neg_one_smul ℝ f, coe_smul, neg_one_smul]

/-- The underlying function of a difference is the difference of the underlying functions. -/
@[simp]
theorem coe_sub (f g : CkHolderSpace k α E F) : ⇑(f - g) = f - g := by
  rw [sub_eq_add_neg, coe_add, coe_neg, sub_eq_add_neg]

/-- The underlying bounded continuous function of a sum. -/
@[simp]
theorem toBoundedContinuousFunction_add (f g : CkHolderSpace k α E F) :
    (f + g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction + g.toBoundedContinuousFunction := by
  ext x
  simp

/-- The underlying bounded continuous function of a scalar multiple. -/
@[simp]
theorem toBoundedContinuousFunction_smul (c : ℝ) (f : CkHolderSpace k α E F) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := by
  ext x
  simp

/-- Forgetting the derivatives is a continuous linear map to bounded continuous functions. -/
def toBoundedContinuousFunctionCLM : CkHolderSpace k α E F →L[ℝ] (E →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction
      map_add' := toBoundedContinuousFunction_add
      map_smul' := toBoundedContinuousFunction_smul } 1 fun f ↦ by
        rw [one_mul]
        exact norm_toBoundedContinuousFunction_le f

@[simp]
theorem toBoundedContinuousFunctionCLM_apply (f : CkHolderSpace k α E F) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := (rfl)

/-- Forgetting the derivatives has operator norm at most one. -/
theorem norm_toBoundedContinuousFunctionCLM_le_one :
    ‖toBoundedContinuousFunctionCLM (k := k) (α := α) (E := E) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The jet of iterated derivatives of a $`C^k` function with bounded derivatives through order
{lean}`k` and globally {lean}`α`-Hölder {lean}`k`-th derivative. -/
private def jetOf (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) : CkHolderJet k α E E F :=
  ofFields
    (fun j : Fin k ↦ BoundedContinuousFunction.ofNormedAddCommGroup (_root_.iteratedFDeriv ℝ j f)
      (hf.continuous_iteratedFDeriv (by exact_mod_cast j.isLt.le)) (hbdd j j.isLt.le).choose
      (hbdd j j.isLt.le).choose_spec)
    (HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (_root_.iteratedFDeriv ℝ k f)
        (hf.continuous_iteratedFDeriv le_rfl) (hbdd k le_rfl).choose
        (hbdd k le_rfl).choose_spec)
      (by rwa [BoundedContinuousFunction.coe_ofNormedAddCommGroup]))

private theorem fieldL_jetOf (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) (i : Fin (k + 1)) (x : E) :
    fieldL i (jetOf f hf hbdd hholder) x = _root_.iteratedFDeriv ℝ i f x := by
  induction i using Fin.lastCases with
  | last =>
    rw [jetOf, fieldL_last_ofFields,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    simp
  | cast j =>
    rw [jetOf, fieldL_castSucc_ofFields]
    simp

private theorem isJetGraph_jetOf (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) :
    IsJetGraph (jetOf f hf hbdd hholder) := fun j x ↦ by
  have hfun : (fieldL j.castSucc (jetOf f hf hbdd hholder) : E → E [×j]→L[ℝ] F) =
      _root_.iteratedFDeriv ℝ j f :=
    funext (fieldL_jetOf f hf hbdd hholder j.castSucc)
  have h := (hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast j.isLt) x).hasFDerivAt
  rw [fderiv_iteratedFDeriv, Function.comp_apply] at h
  rw [hfun, fieldL_jetOf]
  exact h

/-- Build a bounded $`C^{k,\alpha}` map from a $`C^k` function whose iterated derivatives through
order {lean}`k` are bounded and whose {lean}`k`-th iterated derivative is globally {lean}`α`-Hölder.
-/
def ofContDiff (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) : CkHolderSpace k α E F :=
  mk (jetOf f hf hbdd hholder) (isJetGraph_jetOf f hf hbdd hholder)

/-- The underlying function of {lean}`ofContDiff f` is {lean}`f`. -/
@[simp]
theorem coe_ofContDiff (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) :
    ⇑(ofContDiff f hf hbdd hholder) = f := by
  ext x
  rw [← toFun_eq_coe, toFun, iteratedFDeriv, ofContDiff, toJet_mk, fieldL_jetOf,
    iteratedFDeriv_zero_eq_comp]
  simp

/-- A $`C^{k+1}` map on {lean}`E` with bounded derivatives through order $`k + 1` lies in
$`C_b^{k,\alpha}`, for $`\alpha \le 1`: its {lean}`k`-th derivative has a bounded derivative, so it
is {lean}`α`-Hölder. -/
theorem exists_coe_eq_of_contDiff (hα : α ≤ 1) (k : ℕ) {g : E → F}
    (hg : ContDiff ℝ (k + 1 : ℕ) g)
    (hbdd : ∀ i ≤ k + 1, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C) :
    ∃ G : CkHolderSpace k α E F, ⇑G = g := by
  obtain ⟨N₀, hN₀⟩ := hbdd k (by omega)
  obtain ⟨N₁, hN₁⟩ := hbdd (k + 1) le_rfl
  have hH : HolderWith (N₁.toNNReal + 2 * N₀.toNNReal) α (_root_.iteratedFDeriv ℝ k g) :=
    holderWith_of_norm_le_of_norm_fderiv_le hα
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast k.lt_succ_self))
      (fun x ↦ (hN₀ x).trans (Real.le_coe_toNNReal N₀))
      fun x ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact (hN₁ x).trans (Real.le_coe_toNNReal N₁)
  exact ⟨ofContDiff g (hg.of_le (by norm_cast; omega))
    (fun i hi ↦ hbdd i (by omega)) hH.memHolder, coe_ofContDiff _ _ _ _⟩

/-- A common global bound on the jets through order $`k + 1` controls the native Hölder norm. -/
theorem norm_le_of_contDiff_of_norm_iteratedFDeriv_le {g : CkHolderSpace k α E F} (hα : α ≤ 1)
    (hg : ContDiff ℝ (k + 1 : ℕ) g) {M : ℝ≥0}
    (hM : ∀ j ≤ k + 1, ∀ x, ‖_root_.iteratedFDeriv ℝ j g x‖ ≤ M) :
    ‖g‖ ≤ ((k : ℝ) + 4) * M := by
  have hH : HolderWith (M + 2 * M) α (_root_.iteratedFDeriv ℝ k g) :=
    holderWith_of_norm_le_of_norm_fderiv_le hα
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast k.lt_succ_self))
      (hM k k.le_succ) fun x => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hM (k + 1) le_rfl x
  refine (norm_le_of_norm_iteratedFDeriv_le_of_holderWith
    (fun j hj => hM j (hj.trans k.le_succ)) hH).trans_eq ?_
  push_cast
  ring

/-- The derivative identities are closed under uniform convergence of the fields. -/
private theorem isClosed_isJetGraph : IsClosed {J : CkHolderJet k α E E F | IsJetGraph J} := by
  have hset : {J : CkHolderJet k α E E F | IsJetGraph J} =
      ⋂ j : Fin k, (fun J : CkHolderJet k α E E F ↦ (fieldL j.castSucc J, fieldL j.succ J)) ⁻¹'
        {J | ∀ x, HasFDerivAt (J.1 : E → E [×j]→L[ℝ] F)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F (J.2 x)) x} := by
    ext J
    simp [IsJetGraph]
  rw [hset]
  exact isClosed_iInter fun j ↦
    (isClosed_setOf_hasFDerivAt_comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F)
      (continuousMultilinearCurryLeftEquiv ℝ _ F).isometry.uniformContinuous).preimage
      ((fieldL (k := k) (α := α) (X := E) (E := E) (F := F) _).continuous.prodMk
        (fieldL (k := k) (α := α) (X := E) (E := E) (F := F) _).continuous)

/-- Bounded $`C^{k,\alpha}` maps into a Banach space form a Banach space. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (CkHolderSpace k α E F) := by
  unfold CkHolderSpace
  exact isClosed_isJetGraph.completeSpace_coe

attribute [irreducible] instNormedAddCommGroup instNormedSpace _root_.TauCeti.CkHolderSpace

/-! ### The derivative -/

section FDeriv

/-- The derivative of $`f \in C^{k+1,\alpha}` as an element of $`C^{k,\alpha}`; {forward}`fderivL`
is its bundled form. -/
private def fderivAux (f : CkHolderSpace (k + 1) α E F) : CkHolderSpace k α E (E →L[ℝ] F) :=
  ofContDiff (fderiv ℝ f) f.contDiff_fderiv
    (fun _ hi ↦ ⟨‖f‖, fun x ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact f.norm_iteratedFDeriv_apply_le (by omega) x⟩)
    ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.isometry.holderWith_comp_iff.mp
      (by simpa only [← iteratedFDeriv_succ_eq_comp_right'] using
        f.memHolder_iteratedFDeriv.holderWith)).memHolder

private theorem coe_fderivAux (f : CkHolderSpace (k + 1) α E F) : ⇑(fderivAux f) = fderiv ℝ f :=
  coe_ofContDiff _ _ _ _

private theorem iteratedFDeriv_fderivAux (f : CkHolderSpace (k + 1) α E F) (i : Fin (k + 1))
    (x : E) :
    (fderivAux f).iteratedFDeriv i x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) := by
  rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq, coe_fderivAux]
  -- `i.succ` is `i + 1` by definition; unfold the top derivative through `fderiv`.
  exact ((continuousMultilinearCurryRightEquiv' ℝ i E F).apply_symm_apply _).symm.trans
    (congrArg _ iteratedFDeriv_succ_eq_comp_right.symm)

private theorem norm_fderivAux_le (f : CkHolderSpace (k + 1) α E F) : ‖fderivAux f‖ ≤ ‖f‖ := by
  have hfield (i : Fin (k + 1)) : ‖(fderivAux f).iteratedFDeriv i‖ ≤ ‖f.iteratedFDeriv i.succ‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ by
      rw [iteratedFDeriv_fderivAux, LinearIsometryEquiv.norm_map]
      exact (f.iteratedFDeriv i.succ).norm_coe_le_norm x
  have htop : nnHolderNorm α (_root_.iteratedFDeriv ℝ k (fderivAux f)) =
      nnHolderNorm α (_root_.iteratedFDeriv ℝ (k + 1) f) := by
    rw [coe_fderivAux, iteratedFDeriv_succ_eq_comp_right', nnHolderNorm, nnHolderNorm,
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.isometry.eHolderNorm_comp]
  rw [norm_eq, norm_eq f, htop, Fin.sum_univ_succ (f := fun i ↦ ‖f.iteratedFDeriv i‖)]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hfield i,
    norm_nonneg (f.iteratedFDeriv 0)]

variable (k α E F) in
/-- *The derivative* $`f \mapsto Df` from $`C^{k+1,\alpha}` to $`C^{k,\alpha}` with values in
{lean}`E →L[ℝ] F`, a continuous linear map of norm at most one: the derivative fields of $`Df` are
those of $`f` of positive order. -/
def fderivL : CkHolderSpace (k + 1) α E F →L[ℝ] CkHolderSpace k α E (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fderivAux
      map_add' f g := ext fun x ↦ by
        simp only [coe_fderivAux, coe_add, Pi.add_apply]
        exact fderiv_add (f.contDiff.differentiable (by simp) x)
          (g.contDiff.differentiable (by simp) x)
      map_smul' c f := ext fun x ↦ by
        simp only [coe_fderivAux, coe_smul, Pi.smul_apply, RingHom.id_apply]
        exact fderiv_const_smul (f.contDiff.differentiable (by simp) x) c }
    1 fun f ↦ by simpa using norm_fderivAux_le f

/-- The values of {forward_lean}`fderivL f` are the Fréchet derivatives of {lean}`f`. -/
@[simp]
theorem fderivL_apply (f : CkHolderSpace (k + 1) α E F) (x : E) :
    fderivL k α E F f x = fderiv ℝ f x :=
  congrFun (coe_fderivAux f) x

theorem coe_fderivL (f : CkHolderSpace (k + 1) α E F) : ⇑(fderivL k α E F f) = fderiv ℝ f :=
  coe_fderivAux f

/-- The derivative fields of {forward_lean}`fderivL f` are those of {lean}`f` of one order more,
with the last variable separated. -/
@[simp]
theorem iteratedFDeriv_fderivL (f : CkHolderSpace (k + 1) α E F) (i : Fin (k + 1)) (x : E) :
    (fderivL k α E F f).iteratedFDeriv i x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) :=
  iteratedFDeriv_fderivAux f i x

/-- The derivative has operator norm at most one. -/
theorem norm_fderivL_le_one : ‖fderivL k α E F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end FDeriv

end CkHolderSpace

/-- Bounded finite-order Hölder maps vanishing outside a prescribed set, as a submodule of the
native derivative-graph space. -/
def supportedCkHolderSubmodule {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (s : Set E) :
    Submodule ℝ (CkHolderSpace k α E F) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

/-- Membership in the supported submodule means vanishing outside its defining set. -/
@[simp]
theorem mem_supportedCkHolderSubmodule_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {α : ℝ≥0} {s : Set E} {f : CkHolderSpace k α E F} :
    f ∈ supportedCkHolderSubmodule k α s ↔ ∀ x ∉ s, f x = 0 := Iff.rfl

/-- The support of an element of the supported Hölder submodule lies in its defining set. -/
theorem support_subset_of_mem_supportedCkHolderSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {α : ℝ≥0} {s : Set E} {f : CkHolderSpace k α E F}
    (hf : f ∈ supportedCkHolderSubmodule k α s) : Function.support f ⊆ s := by
  intro x hx
  by_contra h
  exact hx (hf x h)

/-- An element of the supported Hölder submodule of a compact set has compact support. -/
theorem hasCompactSupport_of_mem_supportedCkHolderSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {α : ℝ≥0} {s : Set E} {f : CkHolderSpace k α E F} (hs : IsCompact s)
    (hf : f ∈ supportedCkHolderSubmodule k α s) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hs
    (support_subset_of_mem_supportedCkHolderSubmodule hf)

/-- The supported $`C^{k,\alpha}` subspace is closed, as an intersection of kernels of evaluations.
-/
theorem isClosed_supportedCkHolderSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (s : Set E) :
    IsClosed (supportedCkHolderSubmodule (F := F) k α s : Set (CkHolderSpace k α E F)) := by
  have h : (supportedCkHolderSubmodule (F := F) k α s : Set (CkHolderSpace k α E F)) =
      ⋂ x ∈ sᶜ, (fun f ↦ CkHolderSpace.toBoundedContinuousFunctionCLM f x) ⁻¹' {0} := by
    ext f
    simp
  rw [h]
  exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage
    ((continuous_eval_const x).comp (ContinuousLinearMap.continuous _))

/-- The supported $`C^{k,\alpha}` subspace is a Banach space when the codomain is. -/
instance instCompleteSpaceSupportedCkHolderSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (k : ℕ) (α : ℝ≥0) (s : Set E) :
    CompleteSpace (supportedCkHolderSubmodule (F := F) k α s) :=
  (isClosed_supportedCkHolderSubmodule k α s).completeSpace_coe

end TauCeti
