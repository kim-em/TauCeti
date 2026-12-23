/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
public import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Connes' self-duality of the cyclic category

A morphism $`f : [m] \longrightarrow [n]` of the paracyclic category $`\Lambda_{\infty}` is a
monotone map $`\mathbb{Z} \to \mathbb{Z}` with $`f(x + (m + 1)) = f(x) + (n + 1)`. Such a map has a
left adjoint $`y \mapsto \min \{x \mid y \le f(x)\}` and a right adjoint
$`y \mapsto \max \{x \mid f(x) \le y\}` in the sense of Galois connections, and both are again
morphisms $`[n] \longrightarrow [m]` of $`\Lambda_{\infty}`
({forward}`TauCeti.ParacyclicCategory.leftAdjoint`,
{forward}`TauCeti.ParacyclicCategory.rightAdjoint`). Taking left adjoints is a functor
$`\Lambda_{\infty} \to \Lambda_{\infty}^{\mathrm{op}}`, the identity on objects, with inverse given
by right adjoints, so $`\Lambda_{\infty} \simeq \Lambda_{\infty}^{\mathrm{op}}`. Translating the
target of $`f` by $`k(n + 1)` translates the target of its adjoints by $`-k(m + 1)`, so the
equivalence descends to Connes' self-duality $`\Lambda \simeq \Lambda^{\mathrm{op}}` of the cyclic
category \[Connes1983\]. The adjoint construction of the duality is Elmendorf's formula
\[Elmendorf1993\].

## Main definitions

* {forward}`TauCeti.ParacyclicCategory.leftAdjoint`,
  {forward}`TauCeti.ParacyclicCategory.rightAdjoint`: the adjoints of a morphism of
  $`\Lambda_{\infty}`, with {forward}`TauCeti.ParacyclicCategory.gc_leftAdjoint` :
  {forward_lean (ns := TauCeti.ParacyclicCategory)}`GaloisConnection (leftAdjoint f) f` and
  {forward}`TauCeti.ParacyclicCategory.gc_rightAdjoint` :
  {forward_lean (ns := TauCeti.ParacyclicCategory)}`GaloisConnection f (rightAdjoint f)`.
* {forward}`TauCeti.ParacyclicCategory.dualEquiv` :
  {lean}`TauCeti.ParacyclicCategory ≌ TauCeti.ParacyclicCategoryᵒᵖ`.
* {forward}`TauCeti.CyclicCategory.dualEquiv` :
  {lean}`TauCeti.CyclicCategory ≌ TauCeti.CyclicCategoryᵒᵖ`: Connes' self-duality.

## References

* \[Connes1983\] A. Connes, _Cohomologie cyclique et foncteurs Ext^n_, C. R. Acad. Sci. Paris
  Sér. I Math. 296 (1983) 953-958.
* \[Elmendorf1993\] A. D. Elmendorf, _A simple formula for cyclic duality_, Proc. Amer. Math. Soc.
  118 (1993) 709-711.
* T. Nikolaus and P. Scholze, _On topological cyclic homology_, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

namespace ParacyclicCategory

variable {a b c : ParacyclicCategory}

/-- The constant {lean}`|f 0| + |y| + 1` bounding the adjoints of {lean}`f` at {lean}`y`. -/
private abbrev bound (f : a ⟶ b) (y : ℤ) : ℤ := |f 0| + |y| + 1

private lemma apply_neg_bound (f : a ⟶ b) (y : ℤ) :
    f (-(bound f y * ((a.len : ℤ) + 1))) < y := by
  have h := map_add_mul_len f 0 (-bound f y)
  rw [zero_add, neg_mul] at h
  rw [h]
  have : (0 : ℤ) ≤ b.len := by positivity
  have := le_abs_self (f 0)
  have := neg_abs_le y
  nlinarith [abs_nonneg (f 0), abs_nonneg y]

private lemma lt_apply_bound (f : a ⟶ b) (y : ℤ) :
    y < f (bound f y * ((a.len : ℤ) + 1)) := by
  have h := map_add_mul_len f 0 (bound f y)
  rw [zero_add] at h
  rw [h]
  have : (0 : ℤ) ≤ b.len := by positivity
  have := neg_abs_le (f 0)
  have := le_abs_self y
  nlinarith [abs_nonneg (f 0), abs_nonneg y]

private lemma leftAdjoint_bdd (f : a ⟶ b) (y : ℤ) :
    ∀ x : ℤ, y ≤ f x → -(bound f y * ((a.len : ℤ) + 1)) ≤ x := by
  intro x hx
  by_contra! h
  have := f.monotone_coe h.le
  have := apply_neg_bound f y
  omega

private lemma rightAdjoint_bdd (f : a ⟶ b) (y : ℤ) :
    ∀ x : ℤ, f x ≤ y → x ≤ bound f y * ((a.len : ℤ) + 1) := by
  intro x hx
  by_contra! h
  have := f.monotone_coe h.le
  have := lt_apply_bound f y
  omega

/-- The underlying map $`y \mapsto \min \{x \mid y \le f(x)\}` of the left adjoint of {lean}`f`. -/
private def leftAdjointFun (f : a ⟶ b) (y : ℤ) : ℤ :=
  Int.leastOfBdd _ (leftAdjoint_bdd f y) ⟨_, (lt_apply_bound f y).le⟩

/-- The underlying map $`y \mapsto \max \{x \mid f(x) \le y\}` of the right adjoint of {lean}`f`. -/
private def rightAdjointFun (f : a ⟶ b) (y : ℤ) : ℤ :=
  Int.greatestOfBdd _ (rightAdjoint_bdd f y) ⟨_, (apply_neg_bound f y).le⟩

private lemma gc_leftAdjointFun (f : a ⟶ b) : GaloisConnection (leftAdjointFun f) f := by
  intro y x
  have h := (Int.leastOfBdd _ (leftAdjoint_bdd f y) ⟨_, (lt_apply_bound f y).le⟩).property
  refine ⟨fun hx ↦ h.1.trans (f.monotone_coe hx), fun hx ↦ h.2 x hx⟩

private lemma gc_rightAdjointFun (f : a ⟶ b) : GaloisConnection f (rightAdjointFun f) := by
  intro x y
  have h := (Int.greatestOfBdd _ (rightAdjoint_bdd f y) ⟨_, (apply_neg_bound f y).le⟩).property
  refine ⟨fun hx ↦ h.2 x hx, fun hx ↦ (f.monotone_coe hx).trans h.1⟩

private lemma leftAdjointFun_add (f : a ⟶ b) (y : ℤ) :
    leftAdjointFun f (y + ((b.len : ℤ) + 1)) = leftAdjointFun f y + ((a.len : ℤ) + 1) := by
  have gc := gc_leftAdjointFun f
  refine le_antisymm ((gc _ _).2 ?_) ?_
  · rw [AddConstMapClass.map_add_const]
    exact add_le_add_left (gc.le_u_l y) _
  · rw [← le_sub_iff_add_le, gc, AddConstMapClass.map_sub_const, le_sub_iff_add_le]
    exact gc.le_u_l _

private lemma rightAdjointFun_add (f : a ⟶ b) (y : ℤ) :
    rightAdjointFun f (y + ((b.len : ℤ) + 1)) = rightAdjointFun f y + ((a.len : ℤ) + 1) := by
  have gc := gc_rightAdjointFun f
  refine le_antisymm ?_ ((gc _ _).1 ?_)
  · rw [← sub_le_iff_le_add, ← gc, AddConstMapClass.map_sub_const, sub_le_iff_le_add]
    exact gc.l_u_le _
  · rw [AddConstMapClass.map_add_const]
    exact add_le_add_left (gc.l_u_le y) _

/-- The left adjoint $`y \mapsto \min \{x \mid y \le f(x)\}` of a morphism
$`f : [m] \longrightarrow [n]` of $`\Lambda_{\infty}`, a morphism $`[n] \longrightarrow [m]`. -/
def leftAdjoint (f : a ⟶ b) : b ⟶ a where
  toAddConstMap := ⟨leftAdjointFun f, leftAdjointFun_add f⟩
  monotone := (gc_leftAdjointFun f).monotone_l

/-- The right adjoint $`y \mapsto \max \{x \mid f(x) \le y\}` of a morphism
$`f : [m] \longrightarrow [n]` of $`\Lambda_{\infty}`, a morphism $`[n] \longrightarrow [m]`. -/
def rightAdjoint (f : a ⟶ b) : b ⟶ a where
  toAddConstMap := ⟨rightAdjointFun f, rightAdjointFun_add f⟩
  monotone := (gc_rightAdjointFun f).monotone_u

/-- {lean}`leftAdjoint f` is left adjoint to {lean}`f`:
{forward_lean}`leftAdjoint f y ≤ x ↔ y ≤ f x`. -/
lemma gc_leftAdjoint (f : a ⟶ b) : GaloisConnection (leftAdjoint f) f :=
  gc_leftAdjointFun f

/-- {lean}`rightAdjoint f` is right adjoint to {lean}`f`:
{forward_lean}`f x ≤ y ↔ x ≤ rightAdjoint f y`. -/
lemma gc_rightAdjoint (f : a ⟶ b) : GaloisConnection f (rightAdjoint f) :=
  gc_rightAdjointFun f

/-- A morphism {lean}`g` of $`\Lambda_{\infty}` left adjoint to {lean}`f` is {lean}`leftAdjoint f`.
-/
lemma leftAdjoint_eq_of_gc {f : a ⟶ b} {g : b ⟶ a} (h : GaloisConnection g f) :
    leftAdjoint f = g :=
  hom_ext fun _ ↦ (gc_leftAdjoint f).l_unique h fun _ ↦ rfl

/-- A morphism {lean}`g` of $`\Lambda_{\infty}` right adjoint to {lean}`f` is
{lean}`rightAdjoint f`. -/
lemma rightAdjoint_eq_of_gc {f : a ⟶ b} {g : b ⟶ a} (h : GaloisConnection f g) :
    rightAdjoint f = g :=
  hom_ext fun _ ↦ (gc_rightAdjoint f).u_unique h fun _ ↦ rfl

lemma leftAdjoint_id (a : ParacyclicCategory) : leftAdjoint (𝟙 a) = 𝟙 a :=
  leftAdjoint_eq_of_gc GaloisConnection.id

lemma rightAdjoint_id (a : ParacyclicCategory) : rightAdjoint (𝟙 a) = 𝟙 a :=
  rightAdjoint_eq_of_gc GaloisConnection.id

lemma leftAdjoint_comp (f : a ⟶ b) (g : b ⟶ c) :
    leftAdjoint (f ≫ g) = leftAdjoint g ≫ leftAdjoint f :=
  leftAdjoint_eq_of_gc ((gc_leftAdjoint g).compose (gc_leftAdjoint f))

lemma rightAdjoint_comp (f : a ⟶ b) (g : b ⟶ c) :
    rightAdjoint (f ≫ g) = rightAdjoint g ≫ rightAdjoint f :=
  rightAdjoint_eq_of_gc ((gc_rightAdjoint f).compose (gc_rightAdjoint g))

@[simp]
lemma leftAdjoint_rightAdjoint (f : a ⟶ b) : leftAdjoint (rightAdjoint f) = f :=
  leftAdjoint_eq_of_gc (gc_rightAdjoint f)

@[simp]
lemma rightAdjoint_leftAdjoint (f : a ⟶ b) : rightAdjoint (leftAdjoint f) = f :=
  rightAdjoint_eq_of_gc (gc_leftAdjoint f)

/-- The inverse of an isomorphism {lean}`f` of $`\Lambda_{\infty}` is left adjoint to {lean}`f`. -/
lemma gc_inv (f : a ⟶ b) [IsIso f] : GaloisConnection (inv f) f := fun y x ↦ by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [← comp_apply] using f.monotone_coe h
  · simpa [← comp_apply] using (inv f).monotone_coe h

/-- The left adjoint of an isomorphism of $`\Lambda_{\infty}` is its inverse. -/
@[simp]
lemma leftAdjoint_eq_inv (f : a ⟶ b) [IsIso f] : leftAdjoint f = inv f :=
  leftAdjoint_eq_of_gc (gc_inv f)

/-- The right adjoint of an isomorphism of $`\Lambda_{\infty}` is its inverse. -/
@[simp]
lemma rightAdjoint_eq_inv (f : a ⟶ b) [IsIso f] : rightAdjoint f = inv f := by
  simpa using rightAdjoint_leftAdjoint (inv f)

/-- Taking left adjoints, the functor $`\Lambda_{\infty} \to \Lambda_{\infty}^{\mathrm{op}}`
underlying the self-duality of $`\Lambda_{\infty}`. -/
@[expose, simps]
def leftAdjointFunctor : ParacyclicCategory ⥤ ParacyclicCategoryᵒᵖ where
  obj a := op a
  map f := (leftAdjoint f).op
  map_id a := by rw [leftAdjoint_id]; rfl
  map_comp f g := by rw [leftAdjoint_comp]; rfl

/-- Taking right adjoints, a functor $`\Lambda_{\infty} \to \Lambda_{\infty}^{\mathrm{op}}`; its
{name (full := CategoryTheory.Functor.leftOp)}`leftOp` is the inverse of {name}`leftAdjointFunctor`.
-/
@[expose, simps]
def rightAdjointFunctor : ParacyclicCategory ⥤ ParacyclicCategoryᵒᵖ where
  obj a := op a
  map f := (rightAdjoint f).op
  map_id a := by rw [rightAdjoint_id]; rfl
  map_comp f g := by rw [rightAdjoint_comp]; rfl

/-- *The self-duality $`\Lambda_{\infty} \simeq \Lambda_{\infty}^{\mathrm{op}}` of the paracyclic
category*, sending a morphism to its left adjoint, with inverse sending a morphism to its right
adjoint. -/
@[expose]
def dualEquiv : ParacyclicCategory ≌ ParacyclicCategoryᵒᵖ :=
  .mk leftAdjointFunctor rightAdjointFunctor.leftOp
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((rightAdjoint_leftAdjoint f).symm.trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((congrArg Quiver.Hom.op (leftAdjoint_rightAdjoint f.unop)).trans
        (Category.id_comp _).symm))

@[simp]
lemma dualEquiv_functor : dualEquiv.functor = leftAdjointFunctor :=
  rfl

@[simp]
lemma dualEquiv_inverse : dualEquiv.inverse = rightAdjointFunctor.leftOp :=
  rfl

/-- Translating the target of {lean}`f` by $`k(n + 1)` translates the target of
{lean}`leftAdjoint f` by $`-k(m + 1)`. -/
lemma homRel_leftAdjoint {f g : a ⟶ b} (h : homRel f g) :
    homRel (leftAdjoint f) (leftAdjoint g) := by
  obtain ⟨k, hk⟩ := (homRel_iff f g).1 h
  refine (homRel_iff _ _).2 ⟨-k, fun y ↦ eq_of_forall_ge_iff fun x ↦ ?_⟩
  rw [gc_leftAdjoint, hk, ← map_add_mul_len, ← gc_leftAdjoint, neg_mul, add_neg_le_iff_le_add]

/-- Translating the target of {lean}`f` by $`k(n + 1)` translates the target of
{lean}`rightAdjoint f` by $`-k(m + 1)`. -/
lemma homRel_rightAdjoint {f g : a ⟶ b} (h : homRel f g) :
    homRel (rightAdjoint f) (rightAdjoint g) := by
  obtain ⟨k, hk⟩ := (homRel_iff f g).1 h
  refine (homRel_iff _ _).2 ⟨-k, fun y ↦ eq_of_forall_le_iff fun x ↦ ?_⟩
  rw [← gc_rightAdjoint, hk, ← map_add_mul_len, gc_rightAdjoint, neg_mul, le_add_neg_iff_add_le]

end ParacyclicCategory

namespace CyclicCategory

open ParacyclicCategory (leftAdjoint rightAdjoint toCyclic)

/-- Taking left adjoints, the functor $`\Lambda \to \Lambda^{\mathrm{op}}` underlying Connes'
self-duality. -/
@[expose]
def leftAdjointFunctor : CyclicCategory ⥤ CyclicCategoryᵒᵖ :=
  CategoryTheory.Quotient.lift _ (ParacyclicCategory.leftAdjointFunctor ⋙ toCyclic.op)
    fun _ _ _ _ h ↦ congrArg Quiver.Hom.op
      (CategoryTheory.Quotient.sound _ (ParacyclicCategory.homRel_leftAdjoint h))

/-- Taking right adjoints, a functor $`\Lambda \to \Lambda^{\mathrm{op}}`; its
{name (full := CategoryTheory.Functor.leftOp)}`leftOp` is the inverse of {name}`leftAdjointFunctor`.
-/
@[expose]
def rightAdjointFunctor : CyclicCategory ⥤ CyclicCategoryᵒᵖ :=
  CategoryTheory.Quotient.lift _ (ParacyclicCategory.rightAdjointFunctor ⋙ toCyclic.op)
    fun _ _ _ _ h ↦ congrArg Quiver.Hom.op
      (CategoryTheory.Quotient.sound _ (ParacyclicCategory.homRel_rightAdjoint h))

@[simp]
lemma leftAdjointFunctor_obj (X : CyclicCategory) : leftAdjointFunctor.obj X = op X :=
  rfl

@[simp]
lemma rightAdjointFunctor_obj (X : CyclicCategory) : rightAdjointFunctor.obj X = op X :=
  rfl

@[simp]
lemma leftAdjointFunctor_map_toCyclic_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    leftAdjointFunctor.map (toCyclic.map f) = (toCyclic.map (leftAdjoint f)).op :=
  rfl

@[simp]
lemma rightAdjointFunctor_map_toCyclic_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    rightAdjointFunctor.map (toCyclic.map f) = (toCyclic.map (rightAdjoint f)).op :=
  rfl

/-- Connes' self-duality sends the cyclic operator $`\tau_n` to its inverse. -/
@[simp]
lemma leftAdjointFunctor_map_τ (n : ℕ) : leftAdjointFunctor.map (τ n) = (inv (τ n)).op :=
  (leftAdjointFunctor_map_toCyclic_map (ParacyclicCategory.τ n)).trans <| by
    rw [ParacyclicCategory.leftAdjoint_eq_inv, Functor.map_inv]
    simp only [ParacyclicCategory.toCyclic_map_τ]
    -- The sides now differ only in writing `[n]` as `toCyclic.obj (mk n)` or `mk n`.
    rfl

/-- The right-adjoint functor also sends the cyclic operator $`\tau_n` to its inverse. -/
@[simp]
lemma rightAdjointFunctor_map_τ (n : ℕ) : rightAdjointFunctor.map (τ n) = (inv (τ n)).op :=
  (rightAdjointFunctor_map_toCyclic_map (ParacyclicCategory.τ n)).trans <| by
    rw [ParacyclicCategory.rightAdjoint_eq_inv, Functor.map_inv]
    simp only [ParacyclicCategory.toCyclic_map_τ]
    -- The sides now differ only in writing `[n]` as `toCyclic.obj (mk n)` or `mk n`.
    rfl

/-- Right adjoints undo left adjoints in $`\Lambda`. -/
lemma rightAdjointFunctor_map_leftAdjointFunctor_map {X Y : CyclicCategory} (f : X ⟶ Y) :
    (rightAdjointFunctor.map (leftAdjointFunctor.map f).unop).unop = f := by
  induction f using CategoryTheory.Quotient.induction with
  | h f => exact congrArg toCyclic.map (ParacyclicCategory.rightAdjoint_leftAdjoint f)

/-- Left adjoints undo right adjoints in $`\Lambda`. -/
lemma leftAdjointFunctor_map_rightAdjointFunctor_map {X Y : CyclicCategory} (f : X ⟶ Y) :
    (leftAdjointFunctor.map (rightAdjointFunctor.map f).unop).unop = f := by
  induction f using CategoryTheory.Quotient.induction with
  | h f => exact congrArg toCyclic.map (ParacyclicCategory.leftAdjoint_rightAdjoint f)

/-- *Connes' self-duality $`\Lambda \simeq \Lambda^{\mathrm{op}}` of the cyclic category*, sending a
morphism to its left adjoint, with inverse sending a morphism to its right adjoint. -/
@[expose]
def dualEquiv : CyclicCategory ≌ CyclicCategoryᵒᵖ :=
  .mk leftAdjointFunctor rightAdjointFunctor.leftOp
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((rightAdjointFunctor_map_leftAdjointFunctor_map f).symm.trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
      ((congrArg Quiver.Hom.op (leftAdjointFunctor_map_rightAdjointFunctor_map f.unop)).trans
        (Category.id_comp _).symm))

@[simp]
lemma dualEquiv_functor : dualEquiv.functor = leftAdjointFunctor :=
  rfl

@[simp]
lemma dualEquiv_inverse : dualEquiv.inverse = rightAdjointFunctor.leftOp :=
  rfl

end CyclicCategory

end TauCeti
