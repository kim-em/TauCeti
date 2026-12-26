/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopies between homotopies

Two homotopies $`F, G` of type {forward_lean}`ContinuousMap.Homotopy f₀ f₁` are _homotopic_
({forward}`ContinuousMap.Homotopy.Homotopic`) when they are homotopic relative to their ends
$`\{0, 1\} \times X`. At each point $`x` this is a homotopy of the paths
{name}`ContinuousMap.Homotopy.evalAt` of $`F` at $`x` and {name}`ContinuousMap.Homotopy.evalAt` of
$`G` at $`x` traced by $`x`, depending continuously on $`x`. Up to this relation the homotopies
between maps $`X \to Y` behave like the paths of a groupoid, with a parameter in $`X`: concatenation
and reversal respect the relation
({forward (full := ContinuousMap.Homotopy.Homotopic.hcomp)}`Homotopic.hcomp`,
{forward (full := ContinuousMap.Homotopy.Homotopic.symm₂)}`Homotopic.symm₂`), concatenation is
associative and unital, and reversal is inverse to concatenation. The proofs follow the
reparametrization arguments for paths in
{module}`Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic`, carried out uniformly in the
parameter.

Consequently, for a fixed homotopy $`F_0` from $`f_0` to $`f_1`, appending self-homotopies of $`f_1`
to $`F_0` and taking differences (the reverse of $`F_0` followed by $`F`, via
{name}`ContinuousMap.Homotopy.symm` and {name}`ContinuousMap.Homotopy.trans`) are mutually inverse
up to homotopy relative to the ends
({forward (full := ContinuousMap.Homotopy.Homotopic.trans_symm_trans)}`Homotopic.trans_symm_trans`,
{forward (full := ContinuousMap.Homotopy.Homotopic.symm_trans_trans)}`Homotopic.symm_trans_trans`),
and differences satisfy the cocycle law
({forward (full := ContinuousMap.Homotopy.Homotopic.symm_trans_trans_symm_trans)}`Homotopic.symm_trans_trans_symm_trans`).
For a constant map $`f_1 = \operatorname{const}(X, y)`, the self-homotopies of $`f_1` are the
continuous families of loops at $`y` ({name}`ContinuousMap.Homotopy.evalAtEquiv`, in
{module}`TauCeti.Topology.Homotopy.Path`), and the relation above becomes ordinary homotopy of maps
into the loop space ({forward}`ContinuousMap.Homotopy.homotopic_iff_evalAtEquiv`). Together these
identify the classes of nullhomotopies of a map, once one of them is chosen, with the homotopy
classes of maps $`X \to \Omega Y y`.

## Main declarations

* {forward}`ContinuousMap.Homotopy.Homotopic`: homotopy of homotopies relative to their ends.
* {forward}`ContinuousMap.Homotopy.homotopic_iff_exists`: the same relation as a homotopy on
  $`I \times X`.
* {forward}`ContinuousMap.Homotopy.Homotopic.of_reparam`: a homotopy is homotopic to its
  reparametrizations.
* {forward}`ContinuousMap.Homotopy.Homotopic.trans_assoc`,
  {forward (full := ContinuousMap.Homotopy.Homotopic.trans_refl)}`trans_refl`,
  {forward (full := ContinuousMap.Homotopy.Homotopic.refl_trans)}`refl_trans`,
  {forward (full := ContinuousMap.Homotopy.Homotopic.trans_symm)}`trans_symm`,
  {forward (full := ContinuousMap.Homotopy.Homotopic.symm_trans)}`symm_trans`: the groupoid laws.
* {forward}`ContinuousMap.Homotopy.Homotopic.trans_symm_trans`,
  {forward (full := ContinuousMap.Homotopy.Homotopic.symm_trans_trans)}`symm_trans_trans`: appending
  and taking differences are inverse up to homotopy.
* {forward}`ContinuousMap.Homotopy.homotopic_iff_evalAtEquiv`: for homotopies between constant maps,
  the relation is homotopy of the corresponding families of paths.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter III.
-/

public section

open unitInterval Set

namespace ContinuousMap.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ f₂ f₃ : C(X, Y)}

/-! ### Homotopy relative to the ends -/

/-- Two homotopies from {lean}`f₀` to {lean}`f₁` are homotopic when they are homotopic relative to
their ends $`\{0, 1\} \times X`: at every point $`x`, the paths traced by $`x` are homotopic as
paths, continuously in $`x`. -/
def Homotopic (F G : Homotopy f₀ f₁) : Prop :=
  F.toContinuousMap.HomotopicRel G.toContinuousMap ({0, 1} ×ˢ univ)

theorem homotopic_def {F G : Homotopy f₀ f₁} :
    F.Homotopic G ↔ F.toContinuousMap.HomotopicRel G.toContinuousMap ({0, 1} ×ˢ univ) :=
  Iff.rfl

/-- A continuous map $`H : I \times I \times X \to Y` with $`H (0, s, x) = f_0 x` and
$`H (1, s, x) = f_1 x` is a homotopy, relative to the ends, from the homotopy $`H (\cdot, 0, \cdot)`
to the homotopy $`H (\cdot, 1, \cdot)`. -/
theorem Homotopic.of_continuous {F G : Homotopy f₀ f₁} (H : I × I × X → Y) (hH : Continuous H)
    (hH₀ : ∀ s x, H (0, s, x) = f₀ x) (hH₁ : ∀ s x, H (1, s, x) = f₁ x)
    (hF : ∀ t x, H (t, 0, x) = F (t, x)) (hG : ∀ t x, H (t, 1, x) = G (t, x)) :
    F.Homotopic G := by
  refine ⟨{ toFun p := H (p.2.1, p.1, p.2.2)
            map_zero_left p := hF p.1 p.2
            map_one_left p := hG p.1 p.2
            prop' s := ?_ }⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rcases ht with rfl | rfl <;> simp [hH₀, hH₁]

/-- Homotopies {lean}`F` and {lean}`G` from {lean}`f₀` to {lean}`f₁` are homotopic exactly when some
homotopy from {lean}`f₀.comp (ContinuousMap.snd : C(I × X, X))` to
{lean}`f₁.comp (ContinuousMap.snd : C(I × X, X))` on $`I \times X` restricts to {lean}`F` on
$`\{0\} \times X` and to {lean}`G` on $`\{1\} \times X`. -/
theorem homotopic_iff_exists {F G : Homotopy f₀ f₁} :
    F.Homotopic G ↔ ∃ H : Homotopy (f₀.comp .snd) (f₁.comp (.snd : C(I × X, X))),
      (∀ t x, H (t, 0, x) = F (t, x)) ∧ ∀ t x, H (t, 1, x) = G (t, x) := by
  constructor
  · rintro ⟨A⟩
    refine ⟨{ toFun p := A (p.2.1, p.1, p.2.2)
              map_zero_left p := ?_
              map_one_left p := ?_ }, fun t x ↦ A.apply_zero (t, x), fun t x ↦ A.apply_one (t, x)⟩
    · simpa using A.eq_fst p.1 (x := (0, p.2)) (by simp)
    · simpa using A.eq_fst p.1 (x := (1, p.2)) (by simp)
  · rintro ⟨H, h₀, h₁⟩
    exact Homotopic.of_continuous (fun p ↦ H p) H.continuous (fun s x ↦ H.apply_zero (s, x))
      (fun s x ↦ H.apply_one (s, x)) h₀ h₁

namespace Homotopic

/-- Homotopic homotopies trace homotopic paths through every point. -/
theorem evalAt {F G : Homotopy f₀ f₁} (h : F.Homotopic G) (x : X) :
    (F.evalAt x).Homotopic (G.evalAt x) := by
  obtain ⟨H, h₀, h₁⟩ := homotopic_iff_exists.1 h
  refine ⟨{ toFun p := H (p.2, p.1, x)
            map_zero_left t := h₀ t x
            map_one_left t := h₁ t x
            prop' s := ?_ }⟩
  rintro t (rfl | rfl) <;> simp

@[refl]
theorem refl (F : Homotopy f₀ f₁) : F.Homotopic F :=
  HomotopicRel.refl _

@[symm]
theorem symm ⦃F G : Homotopy f₀ f₁⦄ (h : F.Homotopic G) : G.Homotopic F :=
  HomotopicRel.symm h

@[trans]
theorem trans ⦃F G H : Homotopy f₀ f₁⦄ (h₀ : F.Homotopic G) (h₁ : G.Homotopic H) :
    F.Homotopic H :=
  HomotopicRel.trans h₀ h₁

theorem equivalence : Equivalence (Homotopic : Homotopy f₀ f₁ → Homotopy f₀ f₁ → Prop) :=
  ⟨refl, (symm ·), (trans · ·)⟩

/-- Concatenation of homotopies respects homotopy relative to the ends. -/
theorem hcomp {F F' : Homotopy f₀ f₁} {G G' : Homotopy f₁ f₂} (hF : F.Homotopic F')
    (hG : G.Homotopic G') : (F.trans G).Homotopic (F'.trans G') := by
  obtain ⟨A, hA₀, hA₁⟩ := homotopic_iff_exists.1 hF
  obtain ⟨B, hB₀, hB₁⟩ := homotopic_iff_exists.1 hG
  refine homotopic_iff_exists.2 ⟨A.trans B, fun t x ↦ ?_, fun t x ↦ ?_⟩ <;>
    simp only [trans_apply] <;> split_ifs <;> simp [hA₀, hA₁, hB₀, hB₁]

/-- Reversal of homotopies respects homotopy relative to the ends. -/
theorem symm₂ {F F' : Homotopy f₀ f₁} (h : F.Homotopic F') : F.symm.Homotopic F'.symm := by
  obtain ⟨A, hA₀, hA₁⟩ := homotopic_iff_exists.1 h
  exact homotopic_iff_exists.2 ⟨A.symm, fun t x ↦ by simp [hA₀], fun t x ↦ by simp [hA₁]⟩

/-- A homotopy is homotopic to its reparametrization by an endpoint-preserving map
$`\varphi : I \to I`. -/
theorem of_reparam {F G : Homotopy f₀ f₁} (φ : I → I) (hφ : Continuous φ) (h₀ : φ 0 = 0)
    (h₁ : φ 1 = 1) (h : ∀ t x, G (t, x) = F (φ t, x)) : F.Homotopic G := by
  refine of_continuous (fun p ↦ F (Icc.convexComb p.1 (φ p.1) p.2.1, p.2.2)) (by fun_prop)
    (fun s x ↦ ?_) (fun s x ↦ ?_) (fun t x ↦ ?_) (fun t x ↦ ?_)
  · simp [h₀]
  · simp [h₁]
  · simp
  · simp [h]

/-- Concatenation of homotopies is associative up to homotopy relative to the ends. -/
theorem trans_assoc (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) (H : Homotopy f₂ f₃) :
    ((F.trans G).trans H).Homotopic (F.trans (G.trans H)) := by
  refine (of_reparam
    (fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one) fun t x ↦ ?_).symm
  simpa only [← evalAt_trans, Path.coe_reparam, Function.comp_apply, evalAt_apply] using
    DFunLike.congr_fun
      (Path.Homotopy.trans_assoc_reparam (F.evalAt x) (G.evalAt x) (H.evalAt x)) t

/-- The constant homotopy is a right unit for concatenation up to homotopy relative to the ends. -/
theorem trans_refl (F : Homotopy f₀ f₁) : (F.trans (Homotopy.refl f₁)).Homotopic F := by
  refine (of_reparam
    (fun t ↦ ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one) fun t x ↦ ?_).symm
  simpa only [← evalAt_refl, ← evalAt_trans, Path.coe_reparam, Function.comp_apply,
    evalAt_apply] using DFunLike.congr_fun (Path.Homotopy.trans_refl_reparam (F.evalAt x)) t

/-- The constant homotopy is a left unit for concatenation up to homotopy relative to the ends. -/
theorem refl_trans (F : Homotopy f₀ f₁) : ((Homotopy.refl f₀).trans F).Homotopic F := by
  simpa [Homotopy.symm_trans] using (trans_refl F.symm).symm₂

/-- A homotopy followed by its reversal is homotopic, relative to the ends, to the constant
homotopy. -/
theorem trans_symm (F : Homotopy f₀ f₁) : (F.trans F.symm).Homotopic (Homotopy.refl f₀) := by
  refine (of_continuous (F := Homotopy.refl f₀)
    (fun p ↦ Path.Homotopy.reflTransSymm (F.evalAt p.2.2) (p.2.1, p.1)) ?_
    (fun s x ↦ (Path.Homotopy.reflTransSymm (F.evalAt x)).source s)
    (fun s x ↦ (Path.Homotopy.reflTransSymm (F.evalAt x)).target s)
    (fun t x ↦ by simp) (fun t x ↦ by simp [← evalAt_symm, ← evalAt_trans])).symm
  simp only [Path.Homotopy.reflTransSymm_apply, evalAt_apply]
  fun_prop

/-- The reversal of a homotopy followed by the homotopy is homotopic, relative to the ends, to the
constant homotopy. -/
theorem symm_trans (F : Homotopy f₀ f₁) : (F.symm.trans F).Homotopic (Homotopy.refl f₁) := by
  simpa using trans_symm F.symm

/-- Cancellation: following {lean}`F₀` by the difference from {lean}`F₀` to {lean}`G` is homotopic,
relative to the ends, to {lean}`G`. -/
theorem trans_symm_trans (F₀ : Homotopy f₀ f₁) (G : Homotopy f₀ f₂) :
    (F₀.trans (F₀.symm.trans G)).Homotopic G :=
  (trans_assoc _ _ _).symm.trans <| (hcomp (trans_symm F₀) (refl G)).trans (refl_trans G)

/-- Cancellation: the difference from {lean}`F₀` to {lean}`F₀.trans G` is homotopic, relative to the
ends, to {lean}`G`. -/
theorem symm_trans_trans (F₀ : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) :
    (F₀.symm.trans (F₀.trans G)).Homotopic G :=
  (trans_assoc _ _ _).symm.trans <| (hcomp (symm_trans F₀) (refl G)).trans (refl_trans G)

/-- The cocycle law for differences: the difference from {lean}`F` to {lean}`G` followed by the
difference from {lean}`G` to {lean}`H` is homotopic, relative to the ends, to the difference from
{lean}`F` to {lean}`H`. -/
theorem symm_trans_trans_symm_trans (F : Homotopy f₀ f₁) (G : Homotopy f₀ f₂)
    (H : Homotopy f₀ f₃) :
    ((F.symm.trans G).trans (G.symm.trans H)).Homotopic (F.symm.trans H) :=
  (trans_assoc _ _ _).trans <| hcomp (refl _) (trans_symm_trans G H)

end Homotopic

/-- Homotopies between constant maps are homotopic relative to their ends exactly when their
families of paths are homotopic as maps into the space of paths. -/
theorem homotopic_iff_evalAtEquiv {y₀ y₁ : Y} {F G : Homotopy (const X y₀) (const X y₁)} :
    F.Homotopic G ↔ (evalAtEquiv F).Homotopic (evalAtEquiv G) := by
  rw [homotopic_iff_exists]
  constructor
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨{ toContinuousMap := evalAtEquiv (X := I × X) H
              map_zero_left x := Path.ext <| funext fun t ↦ ?_
              map_one_left x := Path.ext <| funext fun t ↦ ?_ }⟩
    · exact (DFunLike.congr_fun (evalAtEquiv_apply (X := I × X) H (0, x)) t).trans <|
        (h₀ t x).trans (DFunLike.congr_fun (evalAtEquiv_apply F x) t).symm
    · exact (DFunLike.congr_fun (evalAtEquiv_apply (X := I × X) H (1, x)) t).trans <|
        (h₁ t x).trans (DFunLike.congr_fun (evalAtEquiv_apply G x) t).symm
  · rintro ⟨K⟩
    refine ⟨evalAtEquiv.symm K.toContinuousMap, fun t x ↦ ?_, fun t x ↦ ?_⟩
    · exact (evalAtEquiv_symm_apply _ t (0, x)).trans <|
        (DFunLike.congr_fun (K.apply_zero x) t).trans <|
          DFunLike.congr_fun (evalAtEquiv_apply F x) t
    · exact (evalAtEquiv_symm_apply _ t (1, x)).trans <|
        (DFunLike.congr_fun (K.apply_one x) t).trans <|
          DFunLike.congr_fun (evalAtEquiv_apply G x) t

end ContinuousMap.Homotopy
