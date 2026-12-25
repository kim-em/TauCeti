/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
public import TauCeti.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.TensorProduct.Graded.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the orthogonal-sum decomposition of Clifford algebras

Mathlib's {name}`CliffordAlgebra.prodEquiv` identifies the Clifford algebra of an orthogonal sum
$`Q_1 \times Q_2` (see {name}`QuadraticMap.prod`) with the graded tensor product
$`\operatorname{evenOdd}(Q_1) \mathbin{\hat\otimes}_R \operatorname{evenOdd}(Q_2)` (see
{name}`CliffordAlgebra.evenOdd`). This file proves that the identification is natural in the two
quadratic spaces. Quadratic isometries $`f_1 : Q_1 \to q_i P_1` and $`f_2 : Q_2 \to q_i P_2` induce
the isometry $`\operatorname{prodMap}(f_1, f_2)` ({name}`QuadraticMap.Isometry.prodMap`) of
orthogonal sums, hence an algebra map $`\operatorname{map}(\operatorname{prodMap}(f_1, f_2))` (via
{name}`CliffordAlgebra.map`), and they induce homomorphisms $`\operatorname{mapEvenOdd}(f_i)` (via
{name}`CliffordAlgebra.mapEvenOdd`) of $`\mathbb{Z}/2`-graded algebras, hence an algebra map of
graded tensor products through {name}`GradedTensorProduct.map`. These two maps correspond under
{name (full := CliffordAlgebra.prodEquiv)}`prodEquiv`, and under its inverse
{name (full := CliffordAlgebra.toProd)}`toProd`. On generators this says that
$`\iota(m_1, m_2) \mapsto \iota(m_1) \mathbin{\hat\otimes} 1 + 1 \mathbin{\hat\otimes} \iota(m_2)`
is carried to
$`\iota(f_1(m_1), f_2(m_2)) \mapsto \iota(f_1(m_1)) \mathbin{\hat\otimes} 1 + 1 \mathbin{\hat\otimes} \iota(f_2(m_2))`.

No hypothesis on the base ring is needed: in particular $`2` need not be invertible, and the forms
may be degenerate.

## Main results

* {forward}`CliffordAlgebra.ofProd_map_prodMap`: the forward map
  {name (full := CliffordAlgebra.ofProd)}`ofProd` of
  {name (full := CliffordAlgebra.prodEquiv)}`prodEquiv` (to which {tactic}`simp` rewrites
  {name (full := CliffordAlgebra.prodEquiv)}`prodEquiv`) intertwines
  $`\operatorname{map}(\operatorname{prodMap}(f_1, f_2))` (via {name}`CliffordAlgebra.map`) with
  $`\operatorname{map}(\operatorname{mapEvenOdd}(f_1), \operatorname{mapEvenOdd}(f_2))` (via
  {name}`GradedTensorProduct.map`).
* {forward}`CliffordAlgebra.map_prodMap_toProd`: the same naturality for the inverse map
  {name (full := CliffordAlgebra.toProd)}`toProd`.
* {forward}`AlgHom.cliffordProdTensor_comp_prodMap`: naturality of the graded tensor product of
  Clifford modules under pulling back both actions along quadratic isometries.

## References

* C. Chevalley, _The Algebraic Theory of Spinors_, Chapter II.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §1.
-/

public section

open QuadraticMap
open scoped TensorProduct

namespace CliffordAlgebra

variable {R M₁ M₂ N₁ N₂ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  {P₁ : QuadraticForm R N₁} {P₂ : QuadraticForm R N₂}

/-- The forward map {name}`ofProd` of {name}`CliffordAlgebra.prodEquiv` is natural: the algebra map
induced by the orthogonal sum {lean}`f₁.prodMap f₂` of two isometries corresponds to the graded
tensor product of the graded algebra maps induced by {lean}`f₁` and {lean}`f₂`. -/
theorem ofProd_comp_map_prodMap (f₁ : Q₁ →qᵢ P₁) (f₂ : Q₂ →qᵢ P₂) :
    (ofProd P₁ P₂).comp (map (f₁.prodMap f₂)) =
      (GradedTensorProduct.map (mapEvenOdd f₁) (mapEvenOdd f₂)).comp (ofProd Q₁ Q₂) := by
  ext m <;> simp

/-- Pointwise form of {name}`CliffordAlgebra.ofProd_comp_map_prodMap`. -/
@[simp]
theorem ofProd_map_prodMap (f₁ : Q₁ →qᵢ P₁) (f₂ : Q₂ →qᵢ P₂) (x : CliffordAlgebra (Q₁.prod Q₂)) :
    ofProd P₁ P₂ (map (f₁.prodMap f₂) x) =
      GradedTensorProduct.map (mapEvenOdd f₁) (mapEvenOdd f₂) (ofProd Q₁ Q₂ x) :=
  DFunLike.congr_fun (ofProd_comp_map_prodMap f₁ f₂) x

/-- The inverse map {name}`toProd` of {name}`CliffordAlgebra.prodEquiv` is natural: it intertwines
the graded tensor product of the graded algebra maps induced by {lean}`f₁` and {lean}`f₂` with the
algebra map induced by their orthogonal sum. -/
theorem map_prodMap_comp_toProd (f₁ : Q₁ →qᵢ P₁) (f₂ : Q₂ →qᵢ P₂) :
    (map (f₁.prodMap f₂)).comp (toProd Q₁ Q₂) =
      (toProd P₁ P₂).comp (GradedTensorProduct.map (mapEvenOdd f₁) (mapEvenOdd f₂)) := by
  ext <;> simp

/-- Pointwise form of {name}`CliffordAlgebra.map_prodMap_comp_toProd`. -/
@[simp]
theorem map_prodMap_toProd (f₁ : Q₁ →qᵢ P₁) (f₂ : Q₂ →qᵢ P₂)
    (x : evenOdd Q₁ ᵍ⊗[R] evenOdd Q₂) :
    map (f₁.prodMap f₂) (toProd Q₁ Q₂ x) =
      toProd P₁ P₂ (GradedTensorProduct.map (mapEvenOdd f₁) (mapEvenOdd f₂) x) :=
  DFunLike.congr_fun (map_prodMap_comp_toProd f₁ f₂) x

end CliffordAlgebra

namespace AlgHom

open CliffordAlgebra

/-- *Naturality of {name}`AlgHom.cliffordProdTensor` under pullback of both actions.* Composing
{lean}`cliffordProdTensor ρ₁ γ hγ hγρ ρ₂` with {lean}`CliffordAlgebra.map (f₁.prodMap f₂)` gives the
graded tensor product of the pulled-back actions {lean}`ρ₁.comp (map f₁)` and
{lean}`ρ₂.comp (map f₂)` with the same grading operator {lean}`γ`. -/
theorem cliffordProdTensor_comp_prodMap {R M₁ M₂ M₁' M₂' E F : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {Q₁' : QuadraticForm R M₁'} {Q₂' : QuadraticForm R M₂'}
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (ρ₁ : CliffordAlgebra Q₁' →ₐ[R] Module.End R E) (γ : Module.End R E)
    (hγ : γ * γ = 1) (hγρ : ∀ v, γ * ρ₁ (ι Q₁' v) = -(ρ₁ (ι Q₁' v) * γ))
    (ρ₂ : CliffordAlgebra Q₂' →ₐ[R] Module.End R F)
    (f₁ : Q₁ →qᵢ Q₁') (f₂ : Q₂ →qᵢ Q₂') :
    (cliffordProdTensor ρ₁ γ hγ hγρ ρ₂).comp (map (f₁.prodMap f₂)) =
      cliffordProdTensor (ρ₁.comp (map f₁)) γ hγ (fun v ↦ by simpa using hγρ (f₁ v))
        (ρ₂.comp (map f₂)) := by
  refine CliffordAlgebra.hom_ext <| LinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
  simp [cliffordProdTensor_ι]

end AlgHom
