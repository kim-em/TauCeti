/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Homotopic.Homotopy
public import TauCeti.Topology.Homotopy.MappingPath.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts through a mapping-path fibre

Let $`f : B \to K` be a map, $`k` a point of $`K` and $`c : X \to B` a map. A lift of $`c` through
the source projection $`\operatorname{MappingPathFiber}(f, k) \to B`
({forward}`TauCeti.MappingPathFiber.Lift` of $`f`, $`k` and $`c`) assigns to each point $`x` a path
from $`f(c(x))` to $`k`, continuously in $`x`. These are exactly the nullhomotopies of $`f \circ c`,
the homotopies from $`f \circ c` to the constant map at $`k`
({forward}`TauCeti.MappingPathFiber.liftEquivHomotopy`), and in particular $`c` lifts exactly when
$`f \circ c` is homotopic to the constant map at $`k`
({forward}`TauCeti.MappingPathFiber.nonempty_lift_iff`).

Two lifts are homotopic over $`c` ({forward}`TauCeti.MappingPathFiber.Lift.Homotopic`) when they are
homotopic through lifts of $`c`, that is, when the corresponding nullhomotopies are homotopic
relative to their ends. A family of loops $`\alpha : X \to \Omega K k` can be appended to a lift,
appending the loop $`\alpha x` to the path of each point
({forward}`TauCeti.MappingPathFiber.Lift.appendLoops`), and two lifts $`l_0 l_1` have the difference
$`x \mapsto` the reverse of the path of $`l_0` at $`x`, followed by the path of $`l_1` at $`x`
({forward}`TauCeti.MappingPathFiber.Lift.difference`). Up to homotopy these operations are inverse:
for every lift $`l_0`, taking differences from $`l_0` identifies the homotopy classes of lifts of
$`c` with the homotopy classes of maps $`X \to \Omega K k`
({forward}`TauCeti.MappingPathFiber.Lift.classEquiv`), and the inverse appends a family of loops to
$`l_0`. Up to homotopy, appending loops is unital and associative, and differences vanish on the
diagonal and satisfy the cocycle law
({forward}`TauCeti.MappingPathFiber.Lift.homotopic_difference_pathTrans_difference`). Differences
are natural under restriction along maps $`X' \to X`
({forward}`TauCeti.MappingPathFiber.Lift.difference_comp`).

This is the classification of lifts through a homotopy fibre. When $`K` is an Eilenberg–MacLane
space $`K(A, n)`, maps from a CW complex $`X` to its loop space $`K(A, n - 1)` represent
$`H^{n-1}(X; A)`, so the homotopy classes of lifts, when there are any, correspond to the elements
of that cohomology group once a reference lift is chosen.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapters I and III.
* C. Redden, _String structures and canonical 3-forms_, Pacific J. Math. 249 (2011),
  Proposition 2.2.
-/

public section

open unitInterval ContinuousMap Topology.Homotopy

namespace TauCeti.MappingPathFiber

variable {X B K : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
  (f : C(B, K)) (k : K) (c : C(X, B))

/-- The lifts of $`c : X \to B` through the source projection {lean}`MappingPathFiber f k → B`. -/
abbrev Lift : Type _ :=
  {l : C(X, MappingPathFiber f k) // (proj f k).comp l = c}

variable {f k c}

namespace Lift

/-- The source point of a lift of {lean}`c` at {lean}`x` is {lean}`c x`. -/
@[simp]
theorem apply_val_fst (l : Lift f k c) (x : X) : (l.val x).val.1 = c x := by
  simpa using DFunLike.congr_fun l.property x

/-- The path from {lean}`f (c x)` to {lean}`k` that a lift of {lean}`c` assigns to the point
{lean}`x`. -/
def path (l : Lift f k c) (x : X) : Path (f (c x)) k where
  toFun t := (l.val x).val.2 t
  source' := by simp [(l.val x).property.1]
  target' := (l.val x).property.2

theorem path_apply (l : Lift f k c) (x : X) (t : I) : l.path x t = (l.val x).val.2 t :=
  (rfl)

/-- Lifts of {lean}`c` are determined by their paths. -/
theorem ext {l₀ l₁ : Lift f k c} (h : ∀ x, l₀.path x = l₁.path x) : l₀ = l₁ := by
  refine Subtype.ext (ContinuousMap.ext fun x ↦ Subtype.ext (Prod.ext (by simp) ?_))
  ext t
  exact DFunLike.congr_fun (h x) t

end Lift

variable (f k c) in
/-- Lifts of {lean}`c` through the mapping-path fibre are the nullhomotopies of $`f \circ c`: a lift
$`l` corresponds to the homotopy {lean}`fun (l : Lift f k c) (t : I) (x : X) => l.path x t` from
$`f \circ c` to the constant map at {lean}`k`. -/
def liftEquivHomotopy : Lift f k c ≃ Homotopy (f.comp c) (const X k) where
  toFun l :=
    { toFun p := l.path p.2 p.1
      continuous_toFun := by simp only [Lift.path_apply]; fun_prop
      map_zero_left x := (l.path x).source
      map_one_left x := (l.path x).target }
  invFun F :=
    ⟨{ toFun x := ⟨(c x, (F.toContinuousMap.comp .prodSwap).curry x), by simp, by simp⟩
       continuous_toFun := by fun_prop },
      ContinuousMap.ext fun x ↦ by simp⟩
  left_inv l := Lift.ext fun x ↦ Path.ext (rfl)
  right_inv _ := (rfl)

@[simp]
theorem liftEquivHomotopy_apply (l : Lift f k c) (t : I) (x : X) :
    liftEquivHomotopy f k c l (t, x) = l.path x t :=
  (rfl)

@[simp]
theorem evalAt_liftEquivHomotopy (l : Lift f k c) (x : X) :
    (liftEquivHomotopy f k c l).evalAt x = l.path x :=
  (rfl)

@[simp]
theorem path_liftEquivHomotopy_symm (F : Homotopy (f.comp c) (const X k)) (x : X) :
    ((liftEquivHomotopy f k c).symm F).path x = F.evalAt x :=
  (rfl)

/-- A map {lean}`c` lifts through the mapping-path fibre exactly when $`f \circ c` is homotopic to
the constant map at {lean}`k`. -/
theorem nonempty_lift_iff : Nonempty (Lift f k c) ↔ (f.comp c).Homotopic (const X k) :=
  (liftEquivHomotopy f k c).nonempty_congr

namespace Lift

/-- Two lifts of {lean}`c` are homotopic over {lean}`c` when they are homotopic through lifts of
{lean}`c`. -/
def Homotopic (l₀ l₁ : Lift f k c) : Prop :=
  l₀.val.HomotopicWith l₁.val fun l ↦ (proj f k).comp l = c

theorem homotopic_def {l₀ l₁ : Lift f k c} :
    l₀.Homotopic l₁ ↔ l₀.val.HomotopicWith l₁.val fun l ↦ (proj f k).comp l = c :=
  Iff.rfl

/-- Lifts of {lean}`c` are homotopic over {lean}`c` exactly when the corresponding nullhomotopies of
$`f \circ c` are homotopic relative to their ends. A homotopy over {lean}`c` is a lift of
{lean}`⇑c ∘ (Prod.snd : I × X → X)` on $`I \times X`, that is, a nullhomotopy of
{lean}`⇑f ∘ ⇑c ∘ (Prod.snd : I × X → X)`. -/
theorem homotopic_iff {l₀ l₁ : Lift f k c} :
    l₀.Homotopic l₁ ↔ (liftEquivHomotopy f k c l₀).Homotopic (liftEquivHomotopy f k c l₁) := by
  rw [Homotopy.homotopic_iff_exists]
  constructor
  · rintro ⟨L⟩
    let L' : Lift f k (c.comp .snd) :=
      ⟨L.toContinuousMap, ContinuousMap.ext fun p ↦ by
        simpa using DFunLike.congr_fun (L.prop p.1) p.2⟩
    exact ⟨liftEquivHomotopy f k _ L',
      fun t x ↦ (liftEquivHomotopy_apply L' t (0, x)).trans (by simp [path_apply, L']),
      fun t x ↦ (liftEquivHomotopy_apply L' t (1, x)).trans (by simp [path_apply, L'])⟩
  · rintro ⟨H, h₀, h₁⟩
    let L' := (liftEquivHomotopy f k (c.comp .snd)).symm H
    -- `H` is a homotopy from `(f.comp c).comp snd`, which is only definitionally
    -- `f.comp (c.comp snd)`, so the lift `c.comp snd` is named explicitly.
    have hL' (t : I) (p : I × X) : L'.path p t = H (t, p) :=
      (DFunLike.congr_fun (path_liftEquivHomotopy_symm (c := c.comp .snd) H p) t).trans
        (Homotopy.evalAt_apply _ _ _)
    exact ⟨{ toContinuousMap := L'.val
             map_zero_left x := Subtype.ext (Prod.ext (by simp [L']) (ContinuousMap.ext fun t ↦ by
               rw [ContinuousMap.toFun_eq_coe, ← path_apply, hL']
               exact h₀ t x))
             map_one_left x := Subtype.ext (Prod.ext (by simp [L']) (ContinuousMap.ext fun t ↦ by
               rw [ContinuousMap.toFun_eq_coe, ← path_apply, hL']
               exact h₁ t x))
             prop' s := ContinuousMap.ext fun x ↦ by simp [L'] }⟩

@[refl]
theorem Homotopic.refl (l : Lift f k c) : l.Homotopic l :=
  homotopic_iff.2 (.refl _)

@[symm]
theorem Homotopic.symm ⦃l₀ l₁ : Lift f k c⦄ (h : l₀.Homotopic l₁) : l₁.Homotopic l₀ :=
  homotopic_iff.2 (homotopic_iff.1 h).symm

@[trans]
theorem Homotopic.trans ⦃l₀ l₁ l₂ : Lift f k c⦄ (h₀ : l₀.Homotopic l₁) (h₁ : l₁.Homotopic l₂) :
    l₀.Homotopic l₂ :=
  homotopic_iff.2 ((homotopic_iff.1 h₀).trans (homotopic_iff.1 h₁))

theorem Homotopic.equivalence : Equivalence (Homotopic : Lift f k c → Lift f k c → Prop) :=
  ⟨Homotopic.refl, (Homotopic.symm ·), (Homotopic.trans · ·)⟩

variable (f k c) in
/-- The setoid of lifts of {lean}`c` up to homotopy over {lean}`c`. -/
def setoid : Setoid (Lift f k c) :=
  ⟨Homotopic, Homotopic.equivalence⟩

@[simp]
theorem setoid_apply (l₀ l₁ : Lift f k c) : setoid f k c l₀ l₁ ↔ l₀.Homotopic l₁ :=
  Iff.rfl

theorem quotientMk_eq_iff {l₀ l₁ : Lift f k c} :
    Quotient.mk (setoid f k c) l₀ = Quotient.mk _ l₁ ↔ l₀.Homotopic l₁ :=
  Quotient.eq

/-- Append to the path of each point $`x` of a lift of {lean}`c` the loop $`\alpha x` at {lean}`k`.
-/
noncomputable def appendLoops (l : Lift f k c) (α : C(X, Ω K k)) : Lift f k c :=
  (liftEquivHomotopy f k c).symm
    ((liftEquivHomotopy f k c l).trans (Homotopy.evalAtEquiv.symm α))

@[simp]
theorem liftEquivHomotopy_appendLoops (l : Lift f k c) (α : C(X, Ω K k)) :
    liftEquivHomotopy f k c (l.appendLoops α) =
      (liftEquivHomotopy f k c l).trans (Homotopy.evalAtEquiv.symm α) :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem path_appendLoops (l : Lift f k c) (α : C(X, Ω K k)) (x : X) :
    (l.appendLoops α).path x = (l.path x).trans (α x) := by
  simp [appendLoops]

/-- The difference of two lifts of {lean}`c`: at each point $`x`, the loop at {lean}`k` that
reverses the path of {lean}`l₀` and then follows the path of {lean}`l₁`. -/
noncomputable def difference (l₀ l₁ : Lift f k c) : C(X, Ω K k) :=
  Homotopy.evalAtEquiv ((liftEquivHomotopy f k c l₀).symm.trans (liftEquivHomotopy f k c l₁))

theorem difference_def (l₀ l₁ : Lift f k c) :
    difference l₀ l₁ =
      Homotopy.evalAtEquiv ((liftEquivHomotopy f k c l₀).symm.trans (liftEquivHomotopy f k c l₁)) :=
  (rfl)

@[simp]
theorem evalAtEquiv_symm_difference (l₀ l₁ : Lift f k c) :
    Homotopy.evalAtEquiv.symm (difference l₀ l₁) =
      (liftEquivHomotopy f k c l₀).symm.trans (liftEquivHomotopy f k c l₁) :=
  Equiv.symm_apply_apply _ _

@[simp]
theorem difference_apply (l₀ l₁ : Lift f k c) (x : X) :
    difference l₀ l₁ x = (l₀.path x).symm.trans (l₁.path x) := by
  simp [difference]

/-- Appending the difference from {lean}`l₀` to {lean}`l₁` to {lean}`l₀` gives a lift homotopic to
{lean}`l₁` over {lean}`c`. So every lift is homotopic over {lean}`c` to {lean}`l₀` with some family
of loops appended. -/
theorem homotopic_appendLoops_difference (l₀ l₁ : Lift f k c) :
    (l₀.appendLoops (difference l₀ l₁)).Homotopic l₁ :=
  homotopic_iff.2 <| by simpa using Homotopy.Homotopic.trans_symm_trans _ _

/-- The difference from {lean}`l₀` to {lean}`l₀` with a family {lean}`α` of loops appended is
homotopic to {lean}`α`. -/
theorem homotopic_difference_appendLoops (l₀ : Lift f k c) (α : C(X, Ω K k)) :
    (difference l₀ (l₀.appendLoops α)).Homotopic α := by
  simpa [difference] using Homotopy.homotopic_iff_evalAtEquiv.1
    (Homotopy.Homotopic.symm_trans_trans (liftEquivHomotopy f k c l₀)
      (Homotopy.evalAtEquiv.symm α))

/-- Appending homotopic families of loops to lifts homotopic over {lean}`c` gives lifts homotopic
over {lean}`c`. -/
theorem Homotopic.appendLoops {l₀ l₁ : Lift f k c} {α β : C(X, Ω K k)} (hl : l₀.Homotopic l₁)
    (hα : α.Homotopic β) : (l₀.appendLoops α).Homotopic (l₁.appendLoops β) :=
  homotopic_iff.2 <| by
    simpa using Homotopy.Homotopic.hcomp (homotopic_iff.1 hl)
      ((Homotopy.homotopic_iff_evalAtEquiv (F := Homotopy.evalAtEquiv.symm α)
        (G := Homotopy.evalAtEquiv.symm β)).2 (by simpa using hα))

/-- The differences between lifts homotopic over {lean}`c` are homotopic. -/
theorem Homotopic.difference {l₀ l₀' l₁ l₁' : Lift f k c} (h₀ : l₀.Homotopic l₀')
    (h₁ : l₁.Homotopic l₁') : (Lift.difference l₀ l₁).Homotopic (Lift.difference l₀' l₁') :=
  Homotopy.homotopic_iff_evalAtEquiv.1
    (Homotopy.Homotopic.hcomp (homotopic_iff.1 h₀).symm₂ (homotopic_iff.1 h₁))

/-- Appending the constant family of constant loops gives a lift homotopic to the original one
over {lean}`c`. -/
theorem homotopic_appendLoops_const_refl (l : Lift f k c) :
    (l.appendLoops (const X (Path.refl k))).Homotopic l :=
  homotopic_iff.2 <| by
    rw [liftEquivHomotopy_appendLoops, Homotopy.evalAtEquiv_symm_const_refl]
    exact Homotopy.Homotopic.trans_refl _

/-- Appending two families of loops in turn is homotopic over {lean}`c` to appending their pointwise
concatenation. -/
theorem homotopic_appendLoops_appendLoops (l : Lift f k c) (α β : C(X, Ω K k)) :
    ((l.appendLoops α).appendLoops β).Homotopic (l.appendLoops (α.pathTrans β)) :=
  homotopic_iff.2 <| by simpa using Homotopy.Homotopic.trans_assoc _ _ _

/-- The difference from a lift to itself is homotopic to the constant family of constant
loops. -/
theorem homotopic_difference_self (l : Lift f k c) :
    (difference l l).Homotopic (const X (Path.refl k)) := by
  rw [difference_def, ← Homotopy.evalAtEquiv_refl]
  exact Homotopy.homotopic_iff_evalAtEquiv.1 (Homotopy.Homotopic.symm_trans _)

/-- The cocycle law: the pointwise concatenation of the difference from {lean}`l₀` to {lean}`l₁` and
the difference from {lean}`l₁` to {lean}`l₂` is homotopic to the difference from {lean}`l₀` to
{lean}`l₂`. -/
theorem homotopic_difference_pathTrans_difference (l₀ l₁ l₂ : Lift f k c) :
    ((difference l₀ l₁).pathTrans (difference l₁ l₂)).Homotopic (difference l₀ l₂) := by
  simp only [difference_def, ← Homotopy.evalAtEquiv_trans]
  exact Homotopy.homotopic_iff_evalAtEquiv.1 (Homotopy.Homotopic.symm_trans_trans_symm_trans _ _ _)

/-- Taking differences from a lift {lean}`l₀` identifies the homotopy classes of lifts of {lean}`c`
over {lean}`c` with the homotopy classes of maps {lean}`X → Ω K k`; the inverse appends a family of
loops to {lean}`l₀`. -/
noncomputable def classEquiv (l₀ : Lift f k c) :
    Quotient (setoid f k c) ≃ Quotient (⟨ContinuousMap.Homotopic,
      ContinuousMap.Homotopic.equivalence⟩ : Setoid C(X, Ω K k)) where
  toFun := Quotient.map (difference l₀) fun _ _ ↦ (Homotopic.refl l₀).difference
  invFun := Quotient.map l₀.appendLoops fun _ _ ↦ (Homotopic.refl l₀).appendLoops
  left_inv q := by
    induction q using Quotient.ind with | _ l₁
    exact Quotient.sound (homotopic_appendLoops_difference l₀ l₁)
  right_inv q := by
    induction q using Quotient.ind with | _ α
    exact Quotient.sound (homotopic_difference_appendLoops l₀ α)

@[simp]
theorem classEquiv_mk (l₀ l₁ : Lift f k c) :
    classEquiv l₀ (Quotient.mk _ l₁) = Quotient.mk _ (difference l₀ l₁) :=
  (rfl)

@[simp]
theorem classEquiv_symm_mk (l₀ : Lift f k c) (α : C(X, Ω K k)) :
    (classEquiv l₀).symm (Quotient.mk _ α) = Quotient.mk _ (l₀.appendLoops α) :=
  (rfl)

/-- Appending two families of loops to the same lift gives lifts homotopic over {lean}`c` exactly
when the families are homotopic. -/
@[simp]
theorem appendLoops_homotopic_appendLoops_iff (l : Lift f k c) {α β : C(X, Ω K k)} :
    (l.appendLoops α).Homotopic (l.appendLoops β) ↔ α.Homotopic β := by
  refine ⟨fun h ↦ ?_, (Homotopic.refl l).appendLoops⟩
  exact ((homotopic_difference_appendLoops l α).symm.trans
    ((Homotopic.refl l).difference h)).trans
    (homotopic_difference_appendLoops l β)

/-! ### Naturality -/

variable {X' : Type*} [TopologicalSpace X']

/-- The restriction of a lift of {lean}`c` along a map $`g : X' \to X`, a lift of $`c \circ g`. -/
def comp (l : Lift f k c) (g : C(X', X)) : Lift f k (c.comp g) :=
  ⟨l.val.comp g, by rw [← ContinuousMap.comp_assoc, l.property]⟩

@[simp]
theorem val_comp (l : Lift f k c) (g : C(X', X)) : (l.comp g).val = l.val.comp g :=
  (rfl)

@[simp]
theorem path_comp (l : Lift f k c) (g : C(X', X)) (x : X') :
    (l.comp g).path x = l.path (g x) :=
  (rfl)

/-- Restricting a lift along {lean}`g` restricts the corresponding nullhomotopy along {lean}`g`. -/
@[simp]
theorem liftEquivHomotopy_comp (l : Lift f k c) (g : C(X', X)) :
    liftEquivHomotopy f k (c.comp g) (l.comp g) = (liftEquivHomotopy f k c l).compContinuousMap g :=
  (rfl)

/-- Restricting lifts along {lean}`g` preserves homotopy over {lean}`c`. -/
theorem Homotopic.comp {l₀ l₁ : Lift f k c} (h : l₀.Homotopic l₁) (g : C(X', X)) :
    (l₀.comp g).Homotopic (l₁.comp g) := by
  obtain ⟨L⟩ := h
  refine ⟨{ toHomotopy := L.toHomotopy.compContinuousMap g, prop' := fun s ↦ ?_ }⟩
  ext x
  simpa using DFunLike.congr_fun (L.prop s) (g x)

/-- Appending loops commutes with restriction along {lean}`g`. -/
@[simp]
theorem appendLoops_comp (l : Lift f k c) (α : C(X, Ω K k)) (g : C(X', X)) :
    (l.appendLoops α).comp g = (l.comp g).appendLoops (α.comp g) :=
  ext fun x ↦ by simp

/-- Differences commute with restriction along {lean}`g`. -/
@[simp]
theorem difference_comp (l₀ l₁ : Lift f k c) (g : C(X', X)) :
    difference (l₀.comp g) (l₁.comp g) = (difference l₀ l₁).comp g := by
  ext x : 1
  simp

end Lift

end TauCeti.MappingPathFiber
