/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import Mathlib.Order.PartialSups
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.CategoryTheory.Functor.InverseSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance of $`\lim` and $`\lim^1` of towers under pro-isomorphisms and cofinal subsequences

Let $`\alpha : F \longrightarrow G` be a morphism of towers in a preadditive category. A
_pro-inverse_ of $`\alpha` with offset
{forward (full := CategoryTheory.Functor.TowerProInverse.σ)}`σ`
({forward}`CategoryTheory.Functor.TowerProInverse`) consists of morphisms
$`\beta n : G_{\sigma n} \longrightarrow F_n`, for some
{forward (full := CategoryTheory.Functor.TowerProInverse.σ)}`σ` with $`n \le \sigma n`, such that
$`\beta n \gg \alpha_n` and $`\alpha_{\sigma n} \gg \beta n` are the transitions of $`G` and of
$`F`. Such data makes $`\alpha` an isomorphism of pro-objects, and we show that it makes $`\alpha`
induce isomorphisms on $`\lim` and on $`\lim^1`, the kernel and the cokernel of the
product–difference maps ({module}`TauCeti.CategoryTheory.Preadditive.Tower.Lim`). No exactness of
products, and no abelian structure, is needed.

The proof is a homotopy equivalence of two-term complexes. The products of $`\alpha` and of the
$`\beta n` give morphisms between the product–difference maps
$`\prod_n F_n \longrightarrow \prod_n F_n` and $`\prod_n G_n \longrightarrow \prod_n G_n` in both
directions. For this the $`\beta n` are first made compatible with the transitions, after replacing
{forward (full := CategoryTheory.Functor.TowerProInverse.σ)}`σ` by its monotone majorant
$`\tau n = \max_{k \le n} \sigma k` and then by $`\tau \circ \tau`; the compatibility is not
assumed. Both composites then differ from the identity by a homotopy whose $`n`-th component is a
finite sum $`\sum_{n \le k < \tau(\tau(n))} \pi_k \gg (F_k \longrightarrow F_n)`. A morphism of
arrows that is a homotopy equivalence induces isomorphisms of kernels and of cokernels
({name}`CategoryTheory.Limits.kernel.mapIsoOfHomotopy`,
{name}`CategoryTheory.Limits.cokernel.mapIsoOfHomotopy`).

A cofinal subsequence $`k \mapsto F_{\varphi k}` of a tower, for a monotone $`\varphi` with
$`k \le \varphi k` (for instance a strictly monotone $`\varphi`), maps to the tower by the
transitions $`F_{\varphi k} \longrightarrow F_k`, and the identities
$`F_{\varphi k} \longrightarrow F_{\varphi k}` form a pro-inverse with offset $`\varphi`. Hence
passing to a cofinal subsequence does not change $`\lim` and $`\lim^1`.

## Main declarations

* {forward}`CategoryTheory.Functor.TowerProInverse`: a levelwise pro-inverse of a morphism of
  towers.
* {forward}`CategoryTheory.Functor.TowerProInverse.towerLimIso`,
  {forward}`CategoryTheory.Functor.TowerProInverse.towerLimOneIso`,
  {forward}`CategoryTheory.Functor.TowerProInverse.isIso_towerLimMap`,
  {forward}`CategoryTheory.Functor.TowerProInverse.isIso_towerLimOneMap`: a morphism of towers with
  a pro-inverse induces isomorphisms on $`\lim` and on $`\lim^1`.
* {forward}`CategoryTheory.Functor.towerSubsequenceHom`: the morphism from a cofinal subsequence of
  a tower to the tower, and {forward}`CategoryTheory.Functor.towerSubsequenceProInverse`, its
  pro-inverse.
* {forward}`CategoryTheory.Functor.towerLimSubsequenceIso`,
  {forward}`CategoryTheory.Functor.towerLimOneSubsequenceIso`: a cofinal subsequence has the same
  $`\lim` and $`\lim^1`.

## References

* C. A. Weibel, _An introduction to homological algebra_, §3.5.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C]

namespace Functor

/-- A _pro-inverse_ with offset {forward (full := CategoryTheory.Functor.TowerProInverse.σ)}`σ` of a
morphism of towers $`\alpha : F \longrightarrow G`: morphisms
$`\beta n : G_{\sigma n} \longrightarrow F_n`, for some
{forward (full := CategoryTheory.Functor.TowerProInverse.σ)}`σ` with $`n \le \sigma n`, such that
$`\beta n \gg \alpha_n` and $`\alpha_{\sigma n} \gg \beta n` are the transitions
$`G_{\sigma n} \longrightarrow G_n` and $`F_{\sigma n} \longrightarrow F_n`. No compatibility of the
$`\beta n` with the transitions is asked for. A pro-inverse makes {lean}`α` an isomorphism of
pro-objects, and {lean}`α` then induces isomorphisms on {name}`lim`
({forward}`TowerProInverse.isIso_towerLimMap`) and on $`\lim^1`
({forward}`TowerProInverse.isIso_towerLimOneMap`). -/
structure TowerProInverse {F G : ℕᵒᵖ ⥤ C} (α : F ⟶ G) where
  /-- The offset of the pro-inverse. -/
  σ : ℕ → ℕ
  le_σ : ∀ n, n ≤ σ n
  /-- The components of the pro-inverse. -/
  β : ∀ n, G.obj (op (σ n)) ⟶ F.obj (op n)
  β_comp_app : ∀ n, β n ≫ α.app (op n) = G.map (homOfLE (le_σ n)).op
  app_comp_β : ∀ n, α.app (op (σ n)) ≫ β n = F.map (homOfLE (le_σ n)).op

namespace TowerProInverse

section Compatible

variable {F G : ℕᵒᵖ ⥤ C} {α : F ⟶ G} (e : TowerProInverse α)

/-! The proofs first replace {forward}`σ` by the monotone majorant
$`\operatorname{partialSups}(\sigma)`, $`n \mapsto \max_{k \le n} \sigma k`, and $`\beta n` by its
composite with the transition $`G_{\max_{k \le n} \sigma k} \longrightarrow G_{\sigma n}`. -/

/-- The pro-inverse with the monotone offset $`\operatorname{partialSups}(\sigma)`,
$`n \mapsto \max_{k \le n} \sigma k`. -/
private def toMonotone : TowerProInverse α where
  σ := partialSups e.σ
  le_σ n := (e.le_σ n).trans (le_partialSups e.σ n)
  β n := G.map (homOfLE (le_partialSups e.σ n)).op ≫ e.β n
  β_comp_app n := by
    rw [Category.assoc, e.β_comp_app, map_homOfLE_op_comp_map_homOfLE_op]
  app_comp_β n := by
    rw [← α.naturality_assoc, e.app_comp_β, map_homOfLE_op_comp_map_homOfLE_op]

/-! Then they use the pro-inverse
$`G_{\sigma(\sigma(n))} \longrightarrow G_{\sigma(n)} \longrightarrow F_n` with offset
$`\sigma \circ \sigma`, for the monotone {forward}`σ`, which is also compatible with the
transitions. -/

private abbrev σ₂ (n : ℕ) : ℕ := e.toMonotone.σ (e.toMonotone.σ n)

private lemma le_σ₂ (n : ℕ) : n ≤ e.σ₂ n :=
  (e.toMonotone.le_σ n).trans (e.toMonotone.le_σ (e.toMonotone.σ n))

private lemma monotone_σ₂ : Monotone e.σ₂ :=
  (partialSups e.σ).monotone.comp (partialSups e.σ).monotone

private def β₂ (n : ℕ) : G.obj (op (e.σ₂ n)) ⟶ F.obj (op n) :=
  G.map (homOfLE (e.toMonotone.le_σ (e.toMonotone.σ n))).op ≫ e.toMonotone.β n

private lemma β₂_comp_app (n : ℕ) :
    e.β₂ n ≫ α.app (op n) = G.map (homOfLE (e.le_σ₂ n)).op := by
  rw [β₂, Category.assoc, e.toMonotone.β_comp_app, map_homOfLE_op_comp_map_homOfLE_op]

private lemma app_comp_β₂ (n : ℕ) :
    α.app (op (e.σ₂ n)) ≫ e.β₂ n = F.map (homOfLE (e.le_σ₂ n)).op := by
  rw [β₂, ← α.naturality_assoc, e.toMonotone.app_comp_β, map_homOfLE_op_comp_map_homOfLE_op]

/-- {name}`β₂` is compatible with the transitions: both sides are $`\beta_{\sigma (n + 1)}` followed
by the transition $`F_{\sigma (n + 1)} \longrightarrow F_n`, since the transition
$`G_{\sigma (\sigma (n + 1))} \longrightarrow G_{\sigma (n + 1)}` is
$`\beta_{\sigma (n + 1)} \gg \alpha_{\sigma (n + 1)}`. -/
private lemma β₂_comp_map (n : ℕ) :
    e.β₂ (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op =
      G.map (homOfLE (e.monotone_σ₂ (Nat.le_succ n))).op ≫ e.β₂ n := by
  have h₂ : e.toMonotone.σ n ≤ e.toMonotone.σ (n + 1) :=
    (partialSups e.σ).monotone (Nat.le_succ n)
  have h₃ := e.toMonotone.le_σ (e.toMonotone.σ (n + 1))
  have key : G.map (homOfLE h₃).op =
      e.toMonotone.β (e.toMonotone.σ (n + 1)) ≫ α.app (op (e.toMonotone.σ (n + 1))) :=
    (e.toMonotone.β_comp_app _).symm
  simp only [β₂, Category.assoc, map_homOfLE_op_comp_map_homOfLE_op_assoc]
  rw [← G.map_homOfLE_op_comp_map_homOfLE_op_assoc h₂ h₃, key, Category.assoc, Category.assoc,
    reassoc_of% e.toMonotone.app_comp_β, ← α.naturality_assoc, e.toMonotone.app_comp_β,
    map_homOfLE_op_comp_map_homOfLE_op, map_homOfLE_op_comp_map_homOfLE_op]

end Compatible

variable [Preadditive C] {F G : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]
  [HasProduct fun n : ℕ ↦ G.obj (op n)] {α : F ⟶ G} (e : TowerProInverse α)

/-- The product of the components of the pro-inverse, $`\prod_n G_n \longrightarrow \prod_n F_n`. -/
private def piβ : (∏ᶜ fun n : ℕ ↦ G.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n) :=
  Pi.lift fun n ↦ Pi.π _ (e.σ₂ n) ≫ e.β₂ n

/-- The morphism $`\prod_n G_n \longrightarrow \prod_n F_n` on the codomains of the
product–difference maps. -/
private def piβ' : (∏ᶜ fun n : ℕ ↦ G.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n) :=
  Pi.lift fun n ↦ G.towerSum (e.σ₂ n) (e.σ₂ n) (e.σ₂ (n + 1)) ≫ e.β₂ n

/-- The homotopy $`\prod_n H_n \longrightarrow \prod_n H_n`, with components
$`\sum_{n \le k < \sigma_2 n} \pi_k \gg (H_k \longrightarrow H_n)`. -/
private def homotopy (H : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ H.obj (op n)] :
    (∏ᶜ fun n : ℕ ↦ H.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ H.obj (op n) :=
  Pi.lift fun n ↦ H.towerSum n n (e.σ₂ n)

private lemma towerDifference_comp_piβ' :
    G.towerDifference ≫ e.piβ' = e.piβ ≫ F.towerDifference := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  have hσ := e.monotone_σ₂ (Nat.le_succ n)
  simp only [piβ', piβ, Category.assoc, Pi.lift_comp_π,
    towerDifference_comp_towerSum_assoc G le_rfl hσ, towerDifference_π, Preadditive.comp_sub,
    Pi.lift_comp_π_assoc, Preadditive.sub_comp, e.β₂_comp_map, towerTransition_of_le G le_rfl,
    towerTransition_of_le G hσ]
  simp

/-- On the side of {lean}`F`: $`(1 - s) \gg h = 1 - \alpha \gg \beta`. -/
private lemma towerDifference_comp_homotopy_left :
    F.towerDifference ≫ e.homotopy F = 𝟙 _ - Limits.Pi.map (fun n ↦ α.app (op n)) ≫ e.piβ := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp [homotopy, piβ, towerDifference_comp_towerSum F le_rfl (e.le_σ₂ n),
    towerTransition_of_le F le_rfl, towerTransition_of_le F (e.le_σ₂ n), ← e.app_comp_β₂,
    Preadditive.sub_comp]

/-- On the side of {lean}`G`: $`(1 - s) \gg h = 1 - \beta \gg \alpha`. -/
private lemma towerDifference_comp_homotopy_right :
    G.towerDifference ≫ e.homotopy G = 𝟙 _ - e.piβ ≫ Limits.Pi.map (fun n ↦ α.app (op n)) := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp [homotopy, piβ, towerDifference_comp_towerSum G le_rfl (e.le_σ₂ n),
    towerTransition_of_le G le_rfl, towerTransition_of_le G (e.le_σ₂ n), ← e.β₂_comp_app,
    Preadditive.sub_comp]

/-- On the side of {lean}`F`: $`h \gg (1 - s) = 1 - \alpha \gg \beta'`. -/
private lemma homotopy_comp_towerDifference_left :
    e.homotopy F ≫ F.towerDifference =
      𝟙 _ - Limits.Pi.map (fun n ↦ α.app (op n)) ≫ e.piβ' := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp only [homotopy, piβ', Category.assoc, towerDifference_π, Preadditive.comp_sub,
    Pi.lift_comp_π_assoc, Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp,
    towerSum_naturality_assoc α, e.app_comp_β₂]
  exact F.towerSum_sub_towerSum_comp (e.le_σ₂ n) (e.monotone_σ₂ (Nat.le_succ n)) (e.le_σ₂ (n + 1))

/-- On the side of {lean}`G`: $`h \gg (1 - s) = 1 - \beta' \gg \alpha`. -/
private lemma homotopy_comp_towerDifference_right :
    e.homotopy G ≫ G.towerDifference =
      𝟙 _ - e.piβ' ≫ Limits.Pi.map (fun n ↦ α.app (op n)) := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp only [homotopy, piβ', Category.assoc, towerDifference_π, Preadditive.comp_sub,
    Pi.lift_comp_π_assoc, Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp, Limits.Pi.map_π,
    e.β₂_comp_app]
  exact G.towerSum_sub_towerSum_comp (e.le_σ₂ n) (e.monotone_σ₂ (Nat.le_succ n)) (e.le_σ₂ (n + 1))

/-- A morphism of towers with a pro-inverse induces an isomorphism $`\lim F \cong \lim G`. -/
def towerLimIso [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    F.towerLim ≅ G.towerLim :=
  kernel.mapIsoOfHomotopy (towerDifference_naturality α) e.towerDifference_comp_piβ'
    (e.homotopy F) e.towerDifference_comp_homotopy_left (e.homotopy G)
    e.towerDifference_comp_homotopy_right

@[simp]
lemma towerLimIso_hom [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    e.towerLimIso.hom = towerLimMap α := by
  simp only [towerLimIso, kernel.mapIsoOfHomotopy_hom]

include e in
/-- A morphism of towers with a pro-inverse induces an isomorphism on {name}`lim`. -/
theorem isIso_towerLimMap [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    IsIso (towerLimMap α) := by
  rw [← e.towerLimIso_hom]
  infer_instance

/-- A morphism of towers with a pro-inverse induces an isomorphism $`\lim^1 F \cong \lim^1 G`. -/
def towerLimOneIso [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    F.towerLimOne ≅ G.towerLimOne :=
  cokernel.mapIsoOfHomotopy (towerDifference_naturality α).symm
    e.towerDifference_comp_piβ'.symm (e.homotopy F) e.homotopy_comp_towerDifference_left
    (e.homotopy G) e.homotopy_comp_towerDifference_right

@[simp]
lemma towerLimOneIso_hom [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    e.towerLimOneIso.hom = towerLimOneMap α := by
  simp only [towerLimOneIso, cokernel.mapIsoOfHomotopy_hom]

include e in
/-- A morphism of towers with a pro-inverse induces an isomorphism on $`\lim^1`. -/
theorem isIso_towerLimOneMap [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    IsIso (towerLimOneMap α) := by
  rw [← e.towerLimOneIso_hom]
  infer_instance

end TowerProInverse

section Subsequence

variable (F : ℕᵒᵖ ⥤ C) {φ : ℕ → ℕ} (hφ : Monotone φ) (hle : ∀ k, k ≤ φ k)

/-- The morphism from the subsequence $`k \mapsto F_{\varphi k}` of a tower, for a monotone
{lean}`φ` with $`k \le \varphi k`, to the tower, by the transitions
$`F_{\varphi k} \longrightarrow F_k`. -/
@[expose, simps]
def towerSubsequenceHom : hφ.functor.op ⋙ F ⟶ F where
  app k := F.map (homOfLE (hle k.unop)).op
  naturality _ _ _ := by
    simp only [Functor.comp_map, ← F.map_comp]
    -- Morphisms of `ℕᵒᵖ` with the same source and target are equal (a subsingleton).
    congr 1

/-- The identities $`F_{\varphi k} \longrightarrow F_{\varphi k}` form a pro-inverse with offset
{lean}`φ` of the morphism from a cofinal subsequence of a tower to the tower. -/
def towerSubsequenceProInverse : TowerProInverse (F.towerSubsequenceHom hφ hle) where
  σ := φ
  le_σ := hle
  β k := 𝟙 (F.obj (op (φ k)))
  β_comp_app _ := Category.id_comp _
  app_comp_β _ := Category.comp_id _

variable [Preadditive C]

/-- A cofinal subsequence $`k \mapsto F_{\varphi k}` of a tower has the same {name}`lim`, through
the transitions $`F_{\varphi k} \longrightarrow F_k`. -/
def towerLimSubsequenceIso [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasKernel F.towerDifference]
    [HasKernel (hφ.functor.op ⋙ F).towerDifference] :
    (hφ.functor.op ⋙ F).towerLim ≅ F.towerLim :=
  (F.towerSubsequenceProInverse hφ hle).towerLimIso

@[simp]
lemma towerLimSubsequenceIso_hom [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasKernel F.towerDifference]
    [HasKernel (hφ.functor.op ⋙ F).towerDifference] :
    (F.towerLimSubsequenceIso hφ hle).hom = towerLimMap (F.towerSubsequenceHom hφ hle) := by
  simp only [towerLimSubsequenceIso, TowerProInverse.towerLimIso_hom]

/-- A cofinal subsequence $`k \mapsto F_{\varphi k}` of a tower has the same $`\lim^1`, through the
transitions $`F_{\varphi k} \longrightarrow F_k`. -/
def towerLimOneSubsequenceIso [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasCokernel F.towerDifference]
    [HasCokernel (hφ.functor.op ⋙ F).towerDifference] :
    (hφ.functor.op ⋙ F).towerLimOne ≅ F.towerLimOne :=
  (F.towerSubsequenceProInverse hφ hle).towerLimOneIso

@[simp]
lemma towerLimOneSubsequenceIso_hom [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasCokernel F.towerDifference]
    [HasCokernel (hφ.functor.op ⋙ F).towerDifference] :
    (F.towerLimOneSubsequenceIso hφ hle).hom =
      towerLimOneMap (F.towerSubsequenceHom hφ hle) := by
  simp only [towerLimOneSubsequenceIso, TowerProInverse.towerLimOneIso_hom]

end Subsequence

end Functor

end CategoryTheory
