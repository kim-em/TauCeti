/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LambdaTree.GromovProduct
public import TauCeti.GroupTheory.LyndonLength.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isometric actions on $`\Lambda`-trees and their based length functions

An element $`g` of a group acting on a set $`X` is _elliptic_ when it fixes a point, an _inversion_
when it fixes no point but $`g^2` does, and _hyperbolic_ when neither $`g` nor $`g^2` fixes a point.
The action is _free_ when every nontrivial element is hyperbolic. For an action on a $`\Lambda`-tree
by isometries these are the three kinds of isometries of a $`\Lambda`-tree, and the groups acting
freely on $`\Lambda`-trees are those studied through their free Lyndon length functions.

For an isometric action of $`G` on a $`\Lambda`-tree $`X` with metric $`d` and a base point $`x`,
the _based length function_ $`g \mapsto d x (g \cdot x)` is a Lyndon length function on $`G`
({forward}`TauCeti.LambdaMetric.IsTree.basedLength`). Since
$`d(x, (g^{-1} \cdot f) \cdot x) = d(g \cdot x, f \cdot x)`, its Gromov products are the Gromov
products $`(g \cdot x \cdot f \cdot x)_x` of the tree, so axiom (L3) is the $`0`-hyperbolicity of
$`\Lambda`-trees and (L4) is the fact that these Gromov products lie in $`\Lambda`.

Squaring an isometry detects hyperbolicity: $`d x (g \cdot x) < d x (g^2 \cdot x)` holds exactly
when $`g` is hyperbolic, whatever the base point
({forward}`TauCeti.LambdaMetric.IsTree.dist_smul_lt_dist_sq_smul_iff`). If
$`d x (g^2 \cdot x) \le d x (g \cdot x)` then the branch point $`w` of $`[x, g^{-1} \cdot x]` and
$`[x, g \cdot x]` is fixed by $`g^2`; conversely a fixed point of $`g^2` bounds $`d x (g^2 \cdot x)`
by $`0`-hyperbolicity. Consequently the based length function is free, meaning it also satisfies
(L5), exactly when the action is free
({forward}`TauCeti.LambdaMetric.IsTree.isFree_basedLength_iff`). This is the easy half of Chiswell's
correspondence between free Lyndon length functions and free actions on $`\Lambda`-trees.

The translation action of $`\Lambda` on the $`\Lambda`-tree $`\Lambda` is free, with based length
function at $`0` the absolute value. On $`\mathbb{Z}` the reflection $`n \mapsto 1 - n` is an
inversion, and on a one-point space every element is elliptic, so only the trivial group acts freely
there.

## Main definitions

* {forward}`TauCeti.LambdaMetric.IsElliptic`, {forward}`TauCeti.LambdaMetric.IsInversion`,
  {forward}`TauCeti.LambdaMetric.IsHyperbolic`: elliptic elements, inversions and hyperbolic
  elements.
* {forward}`TauCeti.LambdaMetric.IsFreeAction`: every nontrivial element acts hyperbolically.
* {forward}`TauCeti.LambdaMetric.IsTree.basedLength`: the based length function
  $`g \mapsto d x (g \cdot x)`.

## Main results

* {forward}`TauCeti.LambdaMetric.IsTree.exists_coe_eq_gromovProduct_basedLength`: the Gromov
  products of a based length function lie in $`\Lambda`.
* {forward}`TauCeti.LambdaMetric.IsTree.dist_smul_lt_dist_sq_smul_iff`:
  $`d x (g \cdot x) < d x (g^2 \cdot x)` if and only if $`g` is hyperbolic.
* {forward}`TauCeti.LambdaMetric.IsTree.isFree_basedLength_iff`: a based length function is free if
  and only if the action is free.
* {forward}`TauCeti.LambdaMetric.basedLength_self_zero`,
  {forward}`TauCeti.LambdaMetric.isFreeAction_self`: the translation action of $`\Lambda` on itself
  is free, with based length function the absolute value.

## References

* I. Chiswell, _Introduction to Λ-trees_, World Scientific, 2001, §§2.1 and 3.1.
* O. Kharlampovich, A. Myasnikov, D. Serbin, *Actions, length functions, and non-Archimedean
  words*, Internat. J. Algebra Comput. 23 (2013), §§4.3–4.4 and §5.
-/

public section

namespace TauCeti.LambdaMetric

variable {Λ G X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-! ### Elliptic elements, inversions and hyperbolic elements -/

section Classification

variable [Monoid G] [MulAction G X] {g : G}

variable (X) in
/-- {lean}`g` is _elliptic_ when it fixes a point of {lean}`X`. -/
def IsElliptic (g : G) : Prop :=
  ∃ x : X, g • x = x

variable (X) in
/-- {lean}`g` is an _inversion_ when it fixes no point of {lean}`X` but $`g^2` does. -/
def IsInversion (g : G) : Prop :=
  ¬IsElliptic X g ∧ IsElliptic X (g ^ 2)

variable (X) in
/-- {lean}`g` is _hyperbolic_ when neither {lean}`g` nor $`g^2` fixes a point of {lean}`X`. -/
def IsHyperbolic (g : G) : Prop :=
  ¬IsElliptic X g ∧ ¬IsElliptic X (g ^ 2)

variable (G X) in
/-- The action of {lean}`G` on {lean}`X` is _free_ (and without inversions) when every nontrivial
element is hyperbolic. -/
def IsFreeAction : Prop :=
  ∀ g : G, g ≠ 1 → IsHyperbolic X g

theorem isElliptic_iff : IsElliptic X g ↔ ∃ x : X, g • x = x :=
  Iff.rfl

/-- An element is elliptic exactly when its set of fixed points is nonempty. -/
theorem isElliptic_iff_nonempty_fixedBy : IsElliptic X g ↔ (MulAction.fixedBy X g).Nonempty :=
  Iff.rfl

theorem isInversion_iff : IsInversion X g ↔ ¬IsElliptic X g ∧ IsElliptic X (g ^ 2) :=
  Iff.rfl

theorem isHyperbolic_iff : IsHyperbolic X g ↔ ¬IsElliptic X g ∧ ¬IsElliptic X (g ^ 2) :=
  Iff.rfl

theorem isFreeAction_iff : IsFreeAction G X ↔ ∀ g : G, g ≠ 1 → IsHyperbolic X g :=
  Iff.rfl

/-- A point fixed by {lean}`g` is fixed by every power of {lean}`g`. -/
theorem IsElliptic.pow (h : IsElliptic X g) (n : ℕ) : IsElliptic X (g ^ n) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, hx, ih]

@[simp]
theorem isElliptic_one [Nonempty X] : IsElliptic X (1 : G) :=
  ⟨Classical.arbitrary X, one_smul G _⟩

/-- An element is hyperbolic exactly when its square fixes no point. -/
theorem isHyperbolic_iff_not_isElliptic_sq : IsHyperbolic X g ↔ ¬IsElliptic X (g ^ 2) :=
  ⟨And.right, fun h => ⟨fun h' => h (h'.pow 2), h⟩⟩

/-- Every element is elliptic, an inversion or hyperbolic, and by definition only one of these. -/
theorem isElliptic_or_isInversion_or_isHyperbolic (g : G) :
    IsElliptic X g ∨ IsInversion X g ∨ IsHyperbolic X g := by
  rw [isInversion_iff, isHyperbolic_iff]
  tauto

/-- On a one-point space every element is elliptic, so only the trivial group acts freely. -/
theorem isFreeAction_iff_subsingleton [Nonempty X] [Subsingleton X] :
    IsFreeAction G X ↔ Subsingleton G := by
  refine ⟨fun h => ⟨fun g₁ g₂ => ?_⟩, fun _ g hg => (hg (Subsingleton.elim g 1)).elim⟩
  have hfix (g : G) : g = 1 := by
    by_contra hg
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (h g hg).1 ⟨x, Subsingleton.elim _ _⟩
  rw [hfix g₁, hfix g₂]

/-- A free action has no inversions. -/
theorem IsFreeAction.not_isInversion (hfree : IsFreeAction G X) (g : G) :
    ¬IsInversion X g := by
  intro hinv
  obtain ⟨hne, hsq⟩ := isInversion_iff.1 hinv
  rcases eq_or_ne g 1 with rfl | hg
  · rw [one_pow] at hsq
    exact hne hsq
  · exact (isHyperbolic_iff.1 (isFreeAction_iff.1 hfree g hg)).2 hsq

end Classification

/-- The reflection $`n \mapsto 1 - n` of $`\mathbb{Z}` is an inversion: it fixes no integer, and its
square is the identity. -/
theorem isInversion_subLeft_one : IsInversion ℤ (Equiv.subLeft (1 : ℤ)) := by
  refine ⟨fun ⟨n, hn⟩ => ?_, ⟨0, by simp [pow_two, Equiv.Perm.smul_def]⟩⟩
  rw [Equiv.Perm.smul_def, Equiv.subLeft_apply] at hn
  omega

/-! ### Based length functions -/

namespace IsTree

variable [Group G] [MulAction G X] {d : LambdaMetric Λ X} (hd : d.IsTree)
  (hG : d.IsIsometricAction G)
include hd hG

/-- The _based length function_ $`g \mapsto d x (g \cdot x)` of an isometric action on a
{lean}`Λ`-tree, at the base point {lean}`x`. Its Gromov products are the Gromov products of the
translates of {lean}`x`, so it is a Lyndon length function because {lean}`Λ`-trees are
$`0`-hyperbolic. -/
def basedLength (x : X) : LyndonLength G Λ where
  toFun g := d x (g • x)
  map_one' := by simp
  map_inv' g := hG.dist_inv_smul g x
  eq_of_lt' g f h hlt := by
    simp only [hG.dist_inv_mul_smul] at hlt ⊢
    -- The two smaller of the three Gromov products `(a · b)_x`, `(a · c)_x`, `(b · c)_x` agree.
    have h₁ := hd.min_dist_add_dist_sub_dist_le x (g • x) (f • x) (h • x)
    have h₂ := hd.min_dist_add_dist_sub_dist_le x (f • x) (g • x) (h • x)
    rw [d.symm (f • x) (g • x)] at h₂
    grind [min_le_iff]

@[simp]
theorem basedLength_apply (x : X) (g : G) :
    hd.basedLength hG x g = d x (g • x) :=
  (rfl)

/-- The Gromov products of a based length function lie in {lean}`Λ`: this is axiom (L4). -/
theorem exists_coe_eq_gromovProduct_basedLength (x : X) (g f : G) :
    ∃ c : Λ, (c : DivisibleHull Λ) = (hd.basedLength hG x).gromovProduct g f := by
  obtain ⟨c, hc⟩ := hd.even_dist_add_dist_sub_dist x (g • x) (f • x)
  refine ⟨c, (LyndonLength.coe_eq_gromovProduct_iff _).2 ?_⟩
  simp only [basedLength_apply, hG.dist_inv_mul_smul, hc, two_nsmul]

/-- If $`g^2` fixes a point, then $`g^2` moves every point at most as far as {lean}`g` does. -/
theorem dist_sq_smul_le_of_isElliptic_sq {g : G} (hg : IsElliptic X (g ^ 2)) (x : X) :
    d x (g ^ 2 • x) ≤ d x (g • x) := by
  -- For a point `q` fixed by `g ^ 2` with `d x (g • q) ≤ d x q`, compare the Gromov products of
  -- `g⁻¹ • x`, `q` and `g • x` at `x`.
  have key (q : X) (hq : g ^ 2 • q = q) (hle : d x (g • q) ≤ d x q) :
      d x (g ^ 2 • x) ≤ d x (g • x) := by
    have H := hd.min_dist_add_dist_sub_dist_le x (g⁻¹ • x) q (g • x)
    have e₁ : d (g⁻¹ • x) q = d x (g • q) := by rw [← hG.dist_smul_smul g, smul_inv_smul]
    have hq' : g • g • q = q := by rw [smul_smul, ← pow_two, hq]
    have e₂ : d q (g • x) = d x (g • q) := by
      conv_lhs => rw [← hq']
      rw [hG.dist_smul_smul g, d.symm]
    have e₃ : d (g⁻¹ • x) (g • x) = d x (g ^ 2 • x) := by
      rw [← hG.dist_smul_smul g, smul_inv_smul, pow_two, mul_smul]
    rw [e₁, e₂, e₃, hG.dist_inv_smul] at H
    grind [min_le_iff]
  obtain ⟨p, hp⟩ := hg
  by_cases hle : d x (g • p) ≤ d x p
  · exact key p hp hle
  -- Otherwise `g • p` is a fixed point of `g ^ 2` with the required property.
  have hgp : g • p = g ^ 2 • g • p := by rw [smul_smul, ← pow_succ, pow_succ', mul_smul, hp]
  refine key (g • p) hgp.symm ?_
  rw [smul_smul, ← pow_two, hp]
  exact (not_le.1 hle).le

/-- If $`g^2` moves a point {lean}`x` at most as far as {lean}`g` does, then $`g^2` fixes the point
where the segments $`[x, g^{-1} \cdot x]` and $`[x, g \cdot x]` branch. -/
theorem isElliptic_sq_of_dist_sq_smul_le {g : G} {x : X} (h : d x (g ^ 2 • x) ≤ d x (g • x)) :
    IsElliptic X (g ^ 2) := by
  obtain ⟨w, hw, hinter⟩ := hd.exists_segment_inter_segment_eq x (g⁻¹ • x) (g • x)
  have hw' : w ∈ hd.segment x (g⁻¹ • x) ∩ hd.segment x (g • x) :=
    hinter ▸ hd.right_mem_segment x w
  have hσ := hd.isSegment_segment x (g • x)
  -- `2 • d x w = 2 • d x (g • x) - d x (g ^ 2 • x) ≥ d x (g • x)`.
  have hc := hd.two_nsmul_dist_eq hw hinter
  have e₀ : d (g⁻¹ • x) (g • x) = d x (g ^ 2 • x) := by
    rw [← hG.dist_smul_smul g, smul_inv_smul, pow_two, mul_smul]
  rw [e₀, hG.dist_inv_smul, two_nsmul] at hc
  have hw₁ := hd.mem_segment_iff.1 hw'.1
  have hw₂ := hd.mem_segment_iff.1 hw'.2
  rw [hG.dist_inv_smul] at hw₁
  -- `g • w` lies on `[x, g • x]`, at distance `d x (g • x) - d x w` from `x`.
  have e₁ : d x (g • w) = d w (g⁻¹ • x) := by rw [← hG.dist_smul_smul g⁻¹, inv_smul_smul, d.symm]
  have e₂ : d (g • w) (g • x) = d x w := by rw [hG.dist_smul_smul g, d.symm]
  have hgw : g • w ∈ hd.segment x (g • x) := hd.mem_segment_iff.2 (by grind)
  -- Since `d x (g • x) - d x w ≤ d x w`, it lies on `[x, w]`, hence on `[x, g⁻¹ • x]`.
  have hgw' : g • w ∈ hd.segment x (g⁻¹ • x) := by
    have : g • w ∈ hd.segment x w := hd.mem_segment_iff.2 <| by
      rw [hσ.dist_eq_abs_sub hgw hw'.2, abs_of_nonpos (by grind)]
      grind
    rw [← hinter] at this
    exact this.1
  -- Applying `g`, the point `g ^ 2 • w` lies on `[x, g • x]` at distance `d x w` from `x`, so it
  -- is `w`.
  have hgw₁ := hd.mem_segment_iff.1 hgw'
  rw [hG.dist_inv_smul] at hgw₁
  have e₃ : d (g • g • w) (g • x) = d x (g • w) := by rw [hG.dist_smul_smul g, d.symm]
  have e₄ : d x (g • g • w) = d (g • w) (g⁻¹ • x) := by
    rw [← hG.dist_smul_smul g⁻¹, inv_smul_smul, d.symm]
  have hggw : g • g • w ∈ hd.segment x (g • x) := hd.mem_segment_iff.2 (by grind)
  have hfix : d w (g • g • w) = 0 := by
    rw [hσ.dist_eq_abs_sub hw'.2 hggw, abs_eq_zero, sub_eq_zero]
    grind
  exact ⟨w, by rw [pow_two, mul_smul, ← d.eq_zero_iff.1 hfix]⟩

/-- $`g^2` moves a point strictly farther than {lean}`g` does exactly when {lean}`g` is hyperbolic.
In particular the comparison does not depend on the point. -/
theorem dist_smul_lt_dist_sq_smul_iff {g : G} (x : X) :
    d x (g • x) < d x (g ^ 2 • x) ↔ IsHyperbolic X g := by
  rw [isHyperbolic_iff_not_isElliptic_sq, ← not_le]
  exact not_congr ⟨hd.isElliptic_sq_of_dist_sq_smul_le hG,
    fun h => hd.dist_sq_smul_le_of_isElliptic_sq hG h x⟩

/-- A based length function is free exactly when the action is free: axiom (L5) for
$`g \mapsto d x (g \cdot x)` says that every nontrivial element is hyperbolic. -/
theorem isFree_basedLength_iff (x : X) : (hd.basedLength hG x).IsFree ↔ IsFreeAction G X := by
  refine ⟨fun hl g hg => ?_, fun h => ⟨hd.exists_coe_eq_gromovProduct_basedLength hG x,
    fun g hg => ?_⟩⟩
  · have := hl.lt_map_sq g hg
    rwa [basedLength_apply, basedLength_apply, hd.dist_smul_lt_dist_sq_smul_iff hG] at this
  · rw [basedLength_apply, basedLength_apply, hd.dist_smul_lt_dist_sq_smul_iff hG]
    exact h g hg

/-- If an isometry {lean}`g` of a {lean}`Λ`-tree $`(X, d)` satisfies $`g^2 \cdot x = x` and
$`f : \Lambda \to X` isometrically parametrises $`[x, g \cdot x]` on {lean}`[0, d x (g • x)]`, then
{lean}`g` reverses {lean}`f`: {lean}`g • f t = f (d x (g • x) - t)` for every
{lean}`t ∈ [0, d x (g • x)]`. -/
theorem smul_apply_of_sq_smul_eq {g : G} {x : X} (hx : g ^ 2 • x = x) {f : Λ → X}
    (hf0 : f 0 = x) (hfD : f (d x (g • x)) = g • x)
    (hf : d.IsometricOn f (Set.Icc 0 (d x (g • x))))
    {t : Λ} (ht : t ∈ Set.Icc 0 (d x (g • x))) :
    g • f t = f (d x (g • x) - t) := by
  have hσ : f '' Set.Icc 0 (d x (g • x)) = hd.segment x (g • x) :=
    hd.isSegment_iff_eq_segment.1 (d.isSegment_iff.2 ⟨f, hf0, hfD, hf, rfl⟩)
  set D := d x (g • x)
  obtain ⟨ht0, htD⟩ := ht
  have ht' : D - t ∈ Set.Icc 0 D := ⟨sub_nonneg.2 htD, sub_le_self D ht0⟩
  have hgx_dist : d x (g • f t) = D - t := by
    have h1 : d x (g • f t) = d (g • x) (f t) := by
      conv_lhs => rw [← hx, pow_two, mul_smul]
      exact hG.dist_smul_smul g (g • x) (f t)
    rw [h1, ← hfD, hf.dist_eq ⟨ht0.trans htD, le_rfl⟩ ⟨ht0, htD⟩, abs_of_nonneg ht'.1]
  have hg_dist : d (g • f t) (g • x) = t := by
    rw [hG.dist_smul_smul, ← hf0, hf.dist_eq ⟨ht0, htD⟩ ⟨le_rfl, ht0.trans htD⟩, sub_zero,
      abs_of_nonneg ht0]
  have hmem₁ : g • f t ∈ hd.segment x (g • x) :=
    hd.mem_segment_iff.2 (by rw [hgx_dist, hg_dist, sub_add_cancel])
  have hmem₂ : f (D - t) ∈ hd.segment x (g • x) := hσ ▸ Set.mem_image_of_mem f ht'
  have hf_dist : d x (f (D - t)) = D - t := by
    rw [← hf0, hf.dist_eq ⟨le_rfl, ht0.trans htD⟩ ht', zero_sub, abs_neg, abs_of_nonneg ht'.1]
  exact hd.eq_of_mem_segment_of_dist_eq hmem₁ hmem₂ (hgx_dist.trans hf_dist.symm)

/-- If {lean}`g` fixes no point of a {lean}`Λ`-tree $`(X, d)` while $`g^2 \cdot x = x`, then the
displacement {lean}`d x (g • x)` is not even in {lean}`Λ` (otherwise {lean}`g` would fix the
midpoint of $`[x, g \cdot x]`). -/
theorem not_even_dist_smul_of_sq_smul_eq {g : G} {x : X} (hne : ¬IsElliptic X g)
    (hx : g ^ 2 • x = x) : ¬Even (d x (g • x)) := by
  rintro ⟨m, hm⟩
  obtain ⟨f, hf0, hfD, hf, -⟩ := d.isSegment_iff.1 (hd.isSegment_segment x (g • x))
  have hm0 : 0 ≤ m := by
    have := d.nonneg x (g • x)
    grind
  have hmIcc : m ∈ Set.Icc 0 (d x (g • x)) := ⟨hm0, by grind⟩
  have hfix := hd.smul_apply_of_sq_smul_eq hG hx hf0 hfD hf hmIcc
  rw [hm, add_sub_cancel_right] at hfix
  exact hne (isElliptic_iff.2 ⟨f m, hfix⟩)

end IsTree

/-! ### The translation action of $`\Lambda` on itself -/

/-- The based length function of the translation action of {lean}`Λ` on itself, at $`0`, is the
absolute value. -/
theorem basedLength_self_zero :
    (isTree_self (Λ := Λ)).basedLength isIsometricAction_self 0 = LyndonLength.absLength Λ := by
  ext a
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  simp [self_apply]

/-- {lean}`Λ` acts freely on the {lean}`Λ`-tree {lean}`Λ` by translations. -/
theorem isFreeAction_self : IsFreeAction (Multiplicative Λ) Λ := by
  rw [← isTree_self.isFree_basedLength_iff isIsometricAction_self 0, basedLength_self_zero]
  exact LyndonLength.isFree_absLength

end TauCeti.LambdaMetric
