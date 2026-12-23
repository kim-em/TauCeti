/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
import scripts.DocRoles

set_option doc.verso true

/-!
# The collapses $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]`

The map {forward_lean}`SSet.prodStdSimplex.toJoinVertex n`, from $`\Delta[1] \otimes \Delta[n]` to
$`\Delta[n + 1]`, sends the vertex $`(0, k)` to $`k` and every vertex $`(1, k)` to the last vertex
$`n + 1`. Viewing $`\Delta[n + 1]` as the join $`\Delta[n] \star \Delta[0]`, it is the identity of
$`\Delta[n]` on $`\{0\} \times \Delta[n]` and collapses $`\{1\} \times \Delta[n]` to the cone point.
Precomposition with it sends an
$`(n + 1)`-simplex of a simplicial set whose last vertex is $`y` and whose face opposite to $`y` is
constant at $`x` to a map $`\Delta[1] \otimes \Delta[n] \longrightarrow X` which is constant at $`x`
on $`\{0\} \times \Delta[n]` and at $`y` on $`\{1\} \times \Delta[n]`. This compares the right
mapping spaces $`\operatorname{Hom}^R_X(x, y)` with the mapping spaces
$`\operatorname{Hom}_X(x, y)`, which are fibres of $`\operatorname{Fun}(\Delta[1], X)`.

Dually, {forward_lean}`SSet.prodStdSimplex.toVertexJoin n`, from $`\Delta[1] \otimes \Delta[n]` to
$`\Delta[n + 1]`, collapses $`\{0\} \times \Delta[n]` to the initial vertex $`0` and sends $`(1, k)`
to $`k + 1`. Viewing $`\Delta[n + 1]` as the cone $`\Delta[0] \star \Delta[n]`, it is the identity
of $`\Delta[n]` on $`\{1\} \times \Delta[n]`. It compares the left mapping spaces
$`\operatorname{Hom}^L_X(x, y)` with the mapping spaces $`\operatorname{Hom}_X(x, y)`.

## Main definitions and results

* {forward_lean}`SSet.prodStdSimplex.toJoinVertex n`: the collapse
  $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]`.
* {forward}`SSet.prodStdSimplex.whiskerLeft_map_toJoinVertex`: it is natural in $`n`, a simplicial
  operator $`f` acting on $`\Delta[n + 1]` through {forward_lean}`SimplexCategory.joinVertex.map f`.
* {forward}`SSet.prodStdSimplex.whiskerRight_δ_one_toJoinVertex`,
  {forward}`SSet.prodStdSimplex.whiskerRight_δ_zero_toJoinVertex`: its restrictions to
  $`\{0\} \times \Delta[n]` and $`\{1\} \times \Delta[n]`.
* {forward}`SSet.prodStdSimplex.toJoinVertex_zero`: for $`n = 0` it is the first projection.
* {forward}`SSet.prodStdSimplex.toJoinVertexSection_toJoinVertex`: it has a section, so it is an
  epimorphism.
* {forward_lean}`SSet.prodStdSimplex.toVertexJoin n`: the dual collapse
  $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]`, with the analogous naturality
  ({forward}`SSet.prodStdSimplex.whiskerLeft_map_toVertexJoin`), restrictions, value at $`n = 0` and
  section.

## References

* J. Lurie, _Higher Topos Theory_, §4.2.1, where this map
  $`\Delta^n \times \Delta^1 \longrightarrow \Delta^n \star \Delta^0` compares the two slice
  constructions.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

namespace prodStdSimplex

variable (n : ℕ)

/-- The monotone map {lean}`Fin 2 × Fin (n + 1) → Fin (n + 2)` which sends $`(0, k)` to $`k` and
$`(1, k)` to the last element. -/
def toJoinVertexOrderHom : Fin 2 × Fin (n + 1) →o Fin (n + 2) where
  toFun z := if z.1 = 0 then z.2.castSucc else Fin.last _
  monotone' := by
    rintro ⟨a, k⟩ ⟨a', k'⟩ ⟨ha, hk⟩
    dsimp only
    split_ifs <;>
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.val_castSucc, Fin.val_last] at * <;>
      lia

/-- The map $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]` which collapses
$`\{1\} \times \Delta[n]` to the last vertex and is the inclusion of the face opposite to the last
vertex on $`\{0\} \times \Delta[n]`. -/
noncomputable def toJoinVertex : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n + 1] where
  app _ := TypeCat.ofHom fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((toJoinVertexOrderHom n).comp
      ((stdSimplex.objEquiv z.1).toOrderHom.prod (stdSimplex.objEquiv z.2).toOrderHom)))

/-- The defining formula of {lean}`toJoinVertexOrderHom n`. -/
lemma toJoinVertexOrderHom_apply (z : Fin 2 × Fin (n + 1)) :
    toJoinVertexOrderHom n z = if z.1 = 0 then z.2.castSucc else Fin.last _ :=
  (rfl)

/-- The vertices of the image of a simplex under {lean}`toJoinVertex n` are the images of its
vertices under {lean}`toJoinVertexOrderHom n`. -/
lemma toJoinVertex_app_apply {d : ℕ} (z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (toJoinVertex n).app _ z i = toJoinVertexOrderHom n (z.1 i, z.2 i) :=
  (rfl)

variable {n} in
/-- The maps {name}`toJoinVertex` are natural: on the second factor, a simplicial operator {lean}`f`
acts on $`\Delta[n + 1]` through {lean}`SimplexCategory.joinVertex.map f`, which fixes the last
vertex. -/
@[reassoc]
lemma whiskerLeft_map_toJoinVertex {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Δ[1] ◁ stdSimplex.map f ≫ toJoinVertex.{u} n =
      toJoinVertex m ≫ stdSimplex.map (SimplexCategory.joinVertex.map f) := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toJoinVertexOrderHom n (z.1 i, f.toOrderHom (z.2 i)) =
    (SimplexCategory.joinVertex.map f).toOrderHom (toJoinVertexOrderHom m (z.1 i, z.2 i)))
  simp only [toJoinVertexOrderHom_apply]
  split_ifs <;> simp

/-- On $`\{0\} \times \Delta[n]`, the map {lean}`toJoinVertex n` is the face of $`\Delta[n + 1]`
opposite to its last vertex. -/
@[reassoc]
lemma whiskerRight_δ_one_toJoinVertex :
    stdSimplex.δ 1 ▷ Δ[n] ≫ toJoinVertex.{u} n = snd _ _ ≫ stdSimplex.δ (Fin.last (n + 1)) := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toJoinVertexOrderHom n (Fin.succAbove 1 (z.1 i), z.2 i) =
    Fin.succAbove (Fin.last _) (z.2 i))
  simp [toJoinVertexOrderHom_apply, Fin.fin_one_eq_zero (z.1 i)]

/-- On $`\{1\} \times \Delta[n]`, the map {lean}`toJoinVertex n` is constant at the last vertex of
$`\Delta[n + 1]`. -/
@[reassoc]
lemma whiskerRight_δ_zero_toJoinVertex :
    stdSimplex.δ 0 ▷ Δ[n] ≫ toJoinVertex.{u} n =
      const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toJoinVertexOrderHom n (Fin.succAbove 0 (z.1 i), z.2 i) =
    Fin.last _)
  simp [toJoinVertexOrderHom_apply]

/-- For $`n = 0`, the map {lean}`toJoinVertex 0 : Δ[1] ⊗ Δ[0] ⟶ Δ[1]` is the first projection. -/
lemma toJoinVertex_zero : toJoinVertex.{u} 0 = fst _ _ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toJoinVertexOrderHom 0 (z.1 i, z.2 i) = z.1 i)
  rw [toJoinVertexOrderHom_apply, Fin.fin_one_eq_zero (z.2 i)]
  split_ifs with h
  · exact h.symm
  · exact ((Fin.eq_one_of_ne_zero _ h).symm : _)

/-- A section of {lean}`toJoinVertex n`: the map
$`\Delta[n + 1] \longrightarrow \Delta[1] \otimes \Delta[n]` sending the vertex $`k \le n` to
$`(0, k)` and the last vertex to $`(1, n)`. -/
noncomputable def toJoinVertexSection : Δ[n + 1] ⟶ (Δ[1] ⊗ Δ[n] : SSet.{u}) :=
  lift (stdSimplex.map (SimplexCategory.joinVertex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)))
    (stdSimplex.σ (Fin.last n))

/-- {lean}`toJoinVertexSection n` is a section of {lean}`toJoinVertex n`. -/
@[reassoc (attr := simp)]
lemma toJoinVertexSection_toJoinVertex :
    toJoinVertexSection n ≫ toJoinVertex.{u} n = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toJoinVertexOrderHom n
    ((SimplexCategory.joinVertex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (z i),
      (SimplexCategory.σ (Fin.last n)).toOrderHom (z i)) = z i)
  generalize z i = k
  induction k using Fin.lastCases with
  | last => simp [toJoinVertexOrderHom_apply]
  | cast k =>
    have : (SimplexCategory.σ (Fin.last n)).toOrderHom k.castSucc = k :=
      Fin.predAbove_last_castSucc
    simp [toJoinVertexOrderHom_apply, this]

/-- The collapse $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]` is an epimorphism,
since it has a section. -/
instance : Epi (toJoinVertex.{u} n) :=
  epi_of_epi_fac (toJoinVertexSection_toJoinVertex n)

/-- The monotone map {lean}`Fin 2 × Fin (n + 1) → Fin (n + 2)` which sends $`(0, k)` to $`0` and
$`(1, k)` to $`k + 1`. -/
def toVertexJoinOrderHom : Fin 2 × Fin (n + 1) →o Fin (n + 2) where
  toFun z := if z.1 = 0 then 0 else z.2.succ
  monotone' := by
    rintro ⟨a, k⟩ ⟨a', k'⟩ ⟨ha, hk⟩
    dsimp only
    split_ifs <;>
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.val_succ] at * <;>
      lia

/-- The map $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]` which collapses
$`\{0\} \times \Delta[n]` to the initial vertex and is the inclusion of the face opposite to the
initial vertex on $`\{1\} \times \Delta[n]`. -/
noncomputable def toVertexJoin : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n + 1] where
  app _ := TypeCat.ofHom fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((toVertexJoinOrderHom n).comp
      ((stdSimplex.objEquiv z.1).toOrderHom.prod (stdSimplex.objEquiv z.2).toOrderHom)))

/-- The defining formula of {lean}`toVertexJoinOrderHom n`. -/
lemma toVertexJoinOrderHom_apply (z : Fin 2 × Fin (n + 1)) :
    toVertexJoinOrderHom n z = if z.1 = 0 then 0 else z.2.succ :=
  (rfl)

/-- The vertices of the image of a simplex under {lean}`toVertexJoin n` are the images of its
vertices under {lean}`toVertexJoinOrderHom n`. -/
lemma toVertexJoin_app_apply {d : ℕ} (z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (toVertexJoin n).app _ z i = toVertexJoinOrderHom n (z.1 i, z.2 i) :=
  (rfl)

variable {n} in
/-- The maps {name}`toVertexJoin` are natural: on the second factor, a simplicial operator {lean}`f`
acts on $`\Delta[n + 1]` through {lean}`SimplexCategory.vertexJoin.map f`, which fixes the initial
vertex. -/
@[reassoc]
lemma whiskerLeft_map_toVertexJoin {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Δ[1] ◁ stdSimplex.map f ≫ toVertexJoin.{u} n =
      toVertexJoin m ≫ stdSimplex.map (SimplexCategory.vertexJoin.map f) := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toVertexJoinOrderHom n (z.1 i, f.toOrderHom (z.2 i)) =
    (SimplexCategory.vertexJoin.map f).toOrderHom (toVertexJoinOrderHom m (z.1 i, z.2 i)))
  simp only [toVertexJoinOrderHom_apply]
  split_ifs
  · exact (SimplexCategory.vertexJoin_map_zero f).symm
  · exact (SimplexCategory.vertexJoin_map_succ f _).symm

/-- On $`\{0\} \times \Delta[n]`, the map {lean}`toVertexJoin n` is constant at the initial vertex
of $`\Delta[n + 1]`. -/
@[reassoc]
lemma whiskerRight_δ_one_toVertexJoin :
    stdSimplex.δ 1 ▷ Δ[n] ≫ toVertexJoin.{u} n = const (stdSimplex.obj₀Equiv.symm 0) := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toVertexJoinOrderHom n (Fin.succAbove 1 (z.1 i), z.2 i) = 0)
  simp [toVertexJoinOrderHom_apply, Fin.fin_one_eq_zero (z.1 i)]

/-- On $`\{1\} \times \Delta[n]`, the map {lean}`toVertexJoin n` is the face of $`\Delta[n + 1]`
opposite to its initial vertex. -/
@[reassoc]
lemma whiskerRight_δ_zero_toVertexJoin :
    stdSimplex.δ 0 ▷ Δ[n] ≫ toVertexJoin.{u} n = snd _ _ ≫ stdSimplex.δ 0 := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toVertexJoinOrderHom n (Fin.succAbove 0 (z.1 i), z.2 i) =
    Fin.succAbove 0 (z.2 i))
  simp [toVertexJoinOrderHom_apply]

/-- For $`n = 0`, the map {lean}`toVertexJoin 0 : Δ[1] ⊗ Δ[0] ⟶ Δ[1]` is the first projection. -/
lemma toVertexJoin_zero : toVertexJoin.{u} 0 = fst _ _ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toVertexJoinOrderHom 0 (z.1 i, z.2 i) = z.1 i)
  rw [toVertexJoinOrderHom_apply, Fin.fin_one_eq_zero (z.2 i)]
  split_ifs with h
  · exact h.symm
  · exact ((Fin.eq_one_of_ne_zero _ h).symm : _)

/-- A section of {lean}`toVertexJoin n`: the map
$`\Delta[n + 1] \longrightarrow \Delta[1] \otimes \Delta[n]` sending the initial vertex to $`(0, 0)`
and the vertex $`k + 1` to $`(1, k)`. -/
noncomputable def toVertexJoinSection : Δ[n + 1] ⟶ (Δ[1] ⊗ Δ[n] : SSet.{u}) :=
  lift (stdSimplex.map (SimplexCategory.vertexJoin.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)))
    (stdSimplex.σ 0)

/-- {lean}`toVertexJoinSection n` is a section of {lean}`toVertexJoin n`. -/
@[reassoc (attr := simp)]
lemma toVertexJoinSection_toVertexJoin :
    toVertexJoinSection n ≫ toVertexJoin.{u} n = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val (?_ : toVertexJoinOrderHom n
    ((SimplexCategory.vertexJoin.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (z i),
      (SimplexCategory.σ 0).toOrderHom (z i)) = z i)
  generalize z i = k
  induction k using Fin.cases with
  | zero =>
    exact ite_eq_left_iff.2 fun h ↦
      (h (SimplexCategory.vertexJoin_map_zero (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))).elim
  | succ k =>
    have : (SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom k.succ = k :=
      Fin.predAbove_zero_succ
    simp [toVertexJoinOrderHom_apply, this, SimplexCategory.vertexJoin_map_succ]

/-- The collapse $`\Delta[1] \otimes \Delta[n] \longrightarrow \Delta[n + 1]` of
$`\{0\} \times \Delta[n]` is an epimorphism, since it has a section. -/
instance : Epi (toVertexJoin.{u} n) :=
  epi_of_epi_fac (toVertexJoinSection_toVertexJoin n)

end prodStdSimplex

end SSet
