/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.CategoryTheory.Functor.InverseSystem
import Mathlib.Order.SuccPred.Nat
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\lim` and $`\lim^1` of a tower in a preadditive category

Let $`F \colon \mathbb{N}^{\mathrm{op}} \to C` be a tower $`F_0 \leftarrow F_1 \leftarrow \cdots` in
a preadditive category whose terms have a product. We define $`\lim F` and $`\lim^1 F` as the kernel
and the cokernel of the product–difference map $`\operatorname{towerDifference}(F) = 1 - s` of
$`\prod_n F_n`. The kernel is a limit of the tower; the cokernel agrees with the first right derived
functor of $`\lim` only under exactness hypotheses on countable products (see the module docstring
of {module}`TauCeti.CategoryTheory.Preadditive.Tower.Difference`).

We prove that both constructions are functorial in morphisms of towers, that they vanish for
pro-zero towers, and that $`\lim^1` vanishes for a tower whose transitions are split epimorphisms
from some index on, in particular for a constant tower and for a tower whose transitions are
eventually isomorphisms. None of this uses exactness of products.

## Main declarations

* {forward}`CategoryTheory.Functor.towerLim`, {forward}`CategoryTheory.Functor.towerLimOne`: the
  kernel and the cokernel of the product–difference map.
* {forward}`CategoryTheory.Functor.towerLimCone`,
  {forward}`CategoryTheory.Functor.isLimitTowerLimCone`,
  {forward}`CategoryTheory.Functor.towerLimIsoLimit`: {forward}`CategoryTheory.Functor.towerLim` of
  $`F` with its projections is a limit of $`F`.
* {forward}`CategoryTheory.Functor.towerLimMap`, {forward}`CategoryTheory.Functor.towerLimOneMap`:
  the morphisms induced by a morphism of towers, with their identity and composition laws.
* {forward}`CategoryTheory.Functor.towerLimMapIso`,
  {forward}`CategoryTheory.Functor.towerLimOneMapIso`: the isomorphisms induced by an isomorphism of
  towers.
* {forward}`CategoryTheory.Functor.isIso_towerLimCone_π_app`: if the transitions from index $`n` on
  are isomorphisms, so is the projection $`\lim F \longrightarrow F_n`.
* {forward}`CategoryTheory.Functor.IsProZero.isZero_towerLim`,
  {forward}`CategoryTheory.Functor.IsProZero.isZero_towerLimOne`: pro-zero towers have
  $`\lim = \lim^1 = 0`.
* {forward}`CategoryTheory.Functor.isSplitEpi_towerDifference_of_le`,
  {forward}`CategoryTheory.Functor.isZero_towerLimOne_of_isSplitEpi_of_le`: if every transition from
  index $`N` on is a split epimorphism, the product–difference map is a split epimorphism and
  $`\lim^1` vanishes; {forward}`CategoryTheory.Functor.isSplitEpi_towerDifference` and
  {forward}`CategoryTheory.Functor.isZero_towerLimOne_of_isSplitEpi` are the case $`N = 0`.
* {forward}`CategoryTheory.Functor.isZero_towerLimOne_of_isIso_of_le`: $`\lim^1` vanishes when the
  transitions are eventually isomorphisms.
* {forward}`CategoryTheory.Functor.towerLimConstIso`,
  {forward}`CategoryTheory.Functor.isZero_towerLimOne_const`: the constant tower on $`A` has
  $`\lim \cong A` and $`\lim^1 = 0`.

## References

* C. A. Weibel, _An introduction to homological algebra_, §3.5.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Defs

variable (F : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- $`\lim F` of a tower {lean}`F`: the kernel of its product–difference map $`1 - s` on
$`\prod_n F_n`. It is a limit of the tower ({forward}`isLimitTowerLimCone`). -/
abbrev towerLim [HasKernel F.towerDifference] : C :=
  Limits.kernel F.towerDifference

/-- $`\lim^1 F` of a tower {lean}`F`: the cokernel of its product–difference map $`1 - s` on
$`\prod_n F_n`. -/
abbrev towerLimOne [HasCokernel F.towerDifference] : C :=
  cokernel F.towerDifference

variable [HasKernel F.towerDifference]

/-- The cone over a tower with vertex {lean}`towerLim F`, whose projections are the components of
the inclusion $`\lim F \longrightarrow \prod_n F_n`. -/
abbrev towerLimCone : Cone F :=
  coneOfTowerDifference (kernel.ι F.towerDifference) (kernel.condition _)

/-- {lean}`towerLim F`, with its projections, is a limit of the tower {lean}`F`. -/
def isLimitTowerLimCone : IsLimit F.towerLimCone :=
  isLimitConeOfTowerDifference (c := KernelFork.ofι (kernel.ι _) (kernel.condition _))
    (kernelIsKernel F.towerDifference)

/-- If the transitions $`F_{m+1} \longrightarrow F_m` of a tower are isomorphisms for $`m \ge n`,
the projection $`\lim F \longrightarrow F_n` is an isomorphism. -/
theorem isIso_towerLimCone_π_app (n : ℕ)
    (h : ∀ m, n ≤ m → IsIso (F.map (homOfLE (Nat.le_succ m)).op)) :
    IsIso (F.towerLimCone.π.app (op n)) :=
  (isEventuallyConstantTo_of_isIso_map_succ (F := F) (m := n) fun m hm ↦ h m hm).isIso_π_of_isLimit
    F.isLimitTowerLimCone

/-- {lean}`towerLim F` is isomorphic to the categorical limit of the tower. -/
def towerLimIsoLimit [HasLimit F] : F.towerLim ≅ limit F :=
  F.isLimitTowerLimCone.conePointUniqueUpToIso (limit.isLimit F)

@[reassoc (attr := simp)]
lemma towerLimIsoLimit_hom_π [HasLimit F] (n : ℕ) :
    F.towerLimIsoLimit.hom ≫ limit.π F (op n) = kernel.ι F.towerDifference ≫ Pi.π _ n :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op n)

@[reassoc (attr := simp)]
lemma towerLimIsoLimit_inv_ι_π [HasLimit F] (n : ℕ) :
    F.towerLimIsoLimit.inv ≫ kernel.ι F.towerDifference ≫ Pi.π _ n = limit.π F (op n) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ (op n)

end Defs

section Map

variable {F G H : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]
  [HasProduct fun n : ℕ ↦ G.obj (op n)] [HasProduct fun n : ℕ ↦ H.obj (op n)]

/-- The morphism $`\lim F \longrightarrow \lim G` induced by a morphism of towers. -/
abbrev towerLimMap [HasKernel F.towerDifference] [HasKernel G.towerDifference] (α : F ⟶ G) :
    F.towerLim ⟶ G.towerLim :=
  kernel.map _ _ (Limits.Pi.map fun n ↦ α.app (op n))
    (Limits.Pi.map fun n ↦ α.app (op n))
    (towerDifference_naturality α)

/-- The morphism $`\lim^1 F \longrightarrow \lim^1 G` induced by a morphism of towers. -/
abbrev towerLimOneMap [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (α : F ⟶ G) : F.towerLimOne ⟶ G.towerLimOne :=
  cokernel.map _ _ (Limits.Pi.map fun n ↦ α.app (op n))
    (Limits.Pi.map fun n ↦ α.app (op n))
    (towerDifference_naturality α).symm

@[simp]
lemma towerLimMap_id [HasKernel F.towerDifference] : towerLimMap (𝟙 F) = 𝟙 _ := by
  ext
  simp [towerLimMap]

@[simp]
lemma towerLimOneMap_id [HasCokernel F.towerDifference] : towerLimOneMap (𝟙 F) = 𝟙 _ := by
  ext
  simp [towerLimOneMap]

@[reassoc]
lemma towerLimMap_comp [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    [HasKernel H.towerDifference] (α : F ⟶ G) (β : G ⟶ H) :
    towerLimMap (α ≫ β) = towerLimMap α ≫ towerLimMap β := by
  ext
  simp [towerLimMap]

@[reassoc]
lemma towerLimOneMap_comp [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    [HasCokernel H.towerDifference] (α : F ⟶ G) (β : G ⟶ H) :
    towerLimOneMap (α ≫ β) = towerLimOneMap α ≫ towerLimOneMap β := by
  ext
  simp [towerLimOneMap, ← Limits.Pi.map_comp_map]

@[simp]
lemma towerLimMap_zero [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    towerLimMap (0 : F ⟶ G) = 0 := by
  ext
  simp [towerLimMap]

@[simp]
lemma towerLimOneMap_zero [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    towerLimOneMap (0 : F ⟶ G) = 0 := by
  have : (Limits.Pi.map fun n ↦ (0 : F.obj (op n) ⟶ G.obj (op n))) = 0 :=
    Pi.hom_ext _ _ fun n ↦ by simp
  ext
  simp [towerLimOneMap, this]

/-- A vanishing composite of morphisms of towers induces a vanishing composite on {name}`lim`. -/
lemma towerLimMap_comp_eq_zero [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    [HasKernel H.towerDifference] {α : F ⟶ G} {β : G ⟶ H} (h : α ≫ β = 0) :
    towerLimMap α ≫ towerLimMap β = 0 := by
  rw [← towerLimMap_comp, h, towerLimMap_zero]

/-- A vanishing composite of morphisms of towers induces a vanishing composite on $`\lim^1`. -/
lemma towerLimOneMap_comp_eq_zero [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    [HasCokernel H.towerDifference] {α : F ⟶ G} {β : G ⟶ H} (h : α ≫ β = 0) :
    towerLimOneMap α ≫ towerLimOneMap β = 0 := by
  rw [← towerLimOneMap_comp, h, towerLimOneMap_zero]

/-- The morphism induced on {name}`lim` is the morphism of limits of the towers. -/
@[reassoc]
lemma towerLimMap_ι_π [HasKernel F.towerDifference] [HasKernel G.towerDifference] (α : F ⟶ G)
    (n : ℕ) :
    towerLimMap α ≫ kernel.ι G.towerDifference ≫ Pi.π _ n =
      kernel.ι F.towerDifference ≫ Pi.π _ n ≫ α.app (op n) := by
  simp [towerLimMap]

/-- The morphism induced on $`\lim^1` is induced by the morphism of products of the terms. -/
@[reassoc]
lemma π_towerLimOneMap [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (α : F ⟶ G) :
    cokernel.π F.towerDifference ≫ towerLimOneMap α =
      Limits.Pi.map (fun n ↦ α.app (op n)) ≫ cokernel.π G.towerDifference := by
  simp [towerLimOneMap]

/-- The morphism induced on {name}`lim` by an integer multiple of a morphism of towers is that
multiple of the induced morphism. -/
@[simp]
lemma towerLimMap_zsmul [HasKernel F.towerDifference] [HasKernel G.towerDifference]
    (k : ℤ) (α : F ⟶ G) : towerLimMap (k • α) = k • towerLimMap α := by
  ext
  simp [towerLimMap]

/-- The morphism induced on $`\lim^1` by an integer multiple of a morphism of towers is that
multiple of the induced morphism. -/
@[simp]
lemma towerLimOneMap_zsmul [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (k : ℤ) (α : F ⟶ G) : towerLimOneMap (k • α) = k • towerLimOneMap α := by
  refine coequalizer.hom_ext ?_
  rw [π_towerLimOneMap, Preadditive.comp_zsmul, π_towerLimOneMap, ← Preadditive.zsmul_comp]
  congr 1
  ext n
  simp

/-- The isomorphism $`\lim F \cong \lim G` induced by an isomorphism of towers. -/
@[expose, simps]
def towerLimMapIso [HasKernel F.towerDifference] [HasKernel G.towerDifference] (e : F ≅ G) :
    F.towerLim ≅ G.towerLim where
  hom := towerLimMap e.hom
  inv := towerLimMap e.inv
  hom_inv_id := by rw [← towerLimMap_comp, e.hom_inv_id, towerLimMap_id]
  inv_hom_id := by rw [← towerLimMap_comp, e.inv_hom_id, towerLimMap_id]

/-- The isomorphism $`\lim^1 F \cong \lim^1 G` induced by an isomorphism of towers. -/
@[expose, simps]
def towerLimOneMapIso [HasCokernel F.towerDifference] [HasCokernel G.towerDifference]
    (e : F ≅ G) : F.towerLimOne ≅ G.towerLimOne where
  hom := towerLimOneMap e.hom
  inv := towerLimOneMap e.inv
  hom_inv_id := by rw [← towerLimOneMap_comp, e.hom_inv_id, towerLimOneMap_id]
  inv_hom_id := by rw [← towerLimOneMap_comp, e.inv_hom_id, towerLimOneMap_id]

end Map

section ProZero

variable {F : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- A pro-zero tower has $`\lim F = 0`. -/
theorem IsProZero.isZero_towerLim (hF : F.IsProZero) [HasKernel F.towerDifference] :
    IsZero F.towerLim := by
  have := hF.isIso_towerDifference
  exact isZero_kernel_of_mono _

/-- A pro-zero tower has $`\lim^1 F = 0`. -/
theorem IsProZero.isZero_towerLimOne (hF : F.IsProZero) [HasCokernel F.towerDifference] :
    IsZero F.towerLimOne := by
  have := hF.isIso_towerDifference
  exact isZero_cokernel_of_epi _

end ProZero

section SplitEpi

variable {F : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- Given sections {lean}`t n` of the transitions for $`n \ge N`, the part of a section of the
product–difference map above {lean}`N`: $`0` up to {lean}`N`, and
$`\operatorname{eventualComponent}(n + 1) = (\operatorname{eventualComponent}(n) - \pi_n) \gg t(n)`
from {lean}`N` on. -/
private def eventualComponent (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) :
    ∀ n : ℕ, (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n)
  | 0 => 0
  | n + 1 => if h : N ≤ n then (eventualComponent N t n - Pi.π _ n) ≫ t n h else 0

private lemma eventualComponent_eq_zero (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) :
    ∀ n, n ≤ N → eventualComponent N t n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp [eventualComponent, show ¬N ≤ n by lia]

/-- The components of a section of the product–difference map. -/
private def splitComponent (N : ℕ) (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (n : ℕ) : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n) :=
  eventualComponent N t n +
    ∑ j ∈ Finset.Ico n N, if h : n ≤ j then Pi.π _ j ≫ F.map (homOfLE h).op else 0

/-- From {lean}`N` on, the components follow the recursion
$`\sigma (n + 1) = (\sigma n - \pi_n) \gg t n`. -/
private lemma splitComponent_succ_of_le (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) {n : ℕ} (hn : N ≤ n) :
    splitComponent N t (n + 1) = (splitComponent N t n - Pi.π _ n) ≫ t n hn := by
  simp [splitComponent, eventualComponent, hn, Finset.Ico_eq_empty_of_le, show N ≤ n + 1 by lia]

/-- Below {lean}`N`, the components follow the recursion
$`\sigma n = \pi_n + \sigma (n + 1) \gg (F_{n+1} \longrightarrow F_n)`. -/
private lemma splitComponent_of_lt (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) {n : ℕ} (hn : n < N) :
    splitComponent N t n =
      Pi.π _ n + splitComponent N t (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op := by
  simp only [splitComponent, eventualComponent_eq_zero N t n hn.le,
    eventualComponent_eq_zero N t (n + 1) hn, zero_add, Finset.sum_eq_sum_Ico_succ_bot hn,
    le_refl, ↓reduceDIte, homOfLE_refl, op_id, F.map_id, Category.comp_id, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : n + 1 ≤ j := (Finset.mem_Ico.1 hj).1
  simp [hj', show n ≤ j by lia, F.map_homOfLE_op_comp_map_homOfLE_op]

/-- *Eventually split towers.* If every transition $`F_{n+1} \longrightarrow F_n` with $`n \ge N`
has a section, the product–difference map of the tower is a split epimorphism. Given $`y`, a
preimage $`x` is $`x_n = \Sigma_{n \le j < N} y_j` (pushed to $`F_n`) below {lean}`N`, and
$`x_N = 0`, $`x_{n+1} = t (x_n - y_n)` from {lean}`N` on. -/
theorem isSplitEpi_towerDifference_of_le (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (ht : ∀ n (h : N ≤ n), t n h ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = 𝟙 _) :
    IsSplitEpi F.towerDifference := by
  refine ⟨⟨Pi.lift (splitComponent N t), Pi.hom_ext _ _ fun n ↦ ?_⟩⟩
  rcases le_or_gt N n with hn | hn
  · simp [Preadditive.comp_sub, splitComponent_succ_of_le N t hn, ht n hn]
  · simp [Preadditive.comp_sub, splitComponent_of_lt N t hn]

/-- If every transition $`F_{n+1} \longrightarrow F_n` of a tower has a section, the
product–difference map is a split epimorphism: given $`y`, the family $`x_0 = 0`,
$`x_{n+1} = t (x_n - y_n)` has $`(1 - s)(x) = y`. -/
theorem isSplitEpi_towerDifference (t : ∀ n : ℕ, F.obj (op n) ⟶ F.obj (op (n + 1)))
    (ht : ∀ n, t n ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = 𝟙 _) :
    IsSplitEpi F.towerDifference :=
  isSplitEpi_towerDifference_of_le 0 (fun n _ ↦ t n) fun n _ ↦ ht n

/-- If the transitions $`F_{n+1} \longrightarrow F_n` are split epimorphisms for all $`n \ge N`,
then $`\lim^1 F = 0`. -/
theorem isZero_towerLimOne_of_isSplitEpi_of_le [HasCokernel F.towerDifference] (N : ℕ)
    (h : ∀ n, N ≤ n → IsSplitEpi (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsZero F.towerLimOne := by
  have := isSplitEpi_towerDifference_of_le N
    (fun n hn ↦ have := h n hn; section_ (F.map (homOfLE (Nat.le_add_right n 1)).op))
    fun n hn ↦ by
      have := h n hn
      exact IsSplitEpi.id _
  exact isZero_cokernel_of_epi _

/-- If every transition of a tower is a split epimorphism, then $`\lim^1 F = 0`. -/
theorem isZero_towerLimOne_of_isSplitEpi [HasCokernel F.towerDifference]
    (h : ∀ n, IsSplitEpi (F.map (homOfLE (Nat.le_add_right n 1)).op)) : IsZero F.towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi_of_le 0 fun n _ ↦ h n

/-- If the transitions $`F_{n+1} \longrightarrow F_n` are isomorphisms for all $`n \ge N`, then
$`\lim^1 F = 0`. -/
theorem isZero_towerLimOne_of_isIso_of_le [HasCokernel F.towerDifference] (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsZero F.towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi_of_le N fun n hn ↦ have := h n hn; inferInstance

end SplitEpi

section Const

variable (A : C) [HasProduct fun n : ℕ ↦ ((Functor.const ℕᵒᵖ).obj A).obj (op n)]

/-- The constant tower on {lean}`A` has $`\lim \cong A`. -/
def towerLimConstIso [HasKernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] :
    ((Functor.const ℕᵒᵖ).obj A).towerLim ≅ A :=
  haveI : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  ((Functor.const ℕᵒᵖ).obj A).isLimitTowerLimCone.conePointUniqueUpToIso (isLimitConstCone _ A)

/-- The isomorphism $`\lim \cong A` for the constant tower on {lean}`A` is the projection to any
term. -/
@[reassoc]
lemma towerLimConstIso_hom [HasKernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] (n : ℕ) :
    (towerLimConstIso A).hom = kernel.ι _ ≫ Pi.π _ n := by
  have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  exact (Category.comp_id _).symm.trans
    (IsLimit.conePointUniqueUpToIso_hom_comp _ (isLimitConstCone _ A) (op n))

/-- The inverse of the isomorphism $`\lim \cong A` for the constant tower on {lean}`A` is a section
of every projection. -/
@[reassoc]
lemma towerLimConstIso_inv_ι_π [HasKernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] (n : ℕ) :
    (towerLimConstIso A).inv ≫ kernel.ι _ ≫ Pi.π _ n = 𝟙 A := by
  have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ (isLimitConstCone _ A) (op n)

/-- The constant tower on {lean}`A` has $`\lim^1 = 0`: its transitions are identities. -/
theorem isZero_towerLimOne_const [HasCokernel ((Functor.const ℕᵒᵖ).obj A).towerDifference] :
    IsZero ((Functor.const ℕᵒᵖ).obj A).towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi fun _ ↦ by
    dsimp
    infer_instance

end Const

end Functor

end CategoryTheory
