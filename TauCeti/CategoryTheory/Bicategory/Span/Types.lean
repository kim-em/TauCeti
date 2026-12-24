/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.BinaryProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Spans in the category of types

Concrete non-flatness and rigidity examples for the span double category of types. The span
{name}`PUnit` $`\leftarrow` {lean}`ULift Bool` $`\to` {name}`PUnit` has endomorphisms in bijection
with {lean}`Bool → Bool`, while every product span $`X \leftarrow X \times Y \to Y` has only the
identity endomorphism.

## Main declarations

* {forward}`TauCeti.Span.boolSpanEndEquiv`: endomorphisms of the Boolean span are Boolean functions.
* {forward}`TauCeti.Span.not_isThin_span_type`: the span hom-category from {name}`PUnit` to itself
  is not thin.
* {forward}`TauCeti.Span.uniqueEndProdSpan`: product spans have a unique endomorphism.

## References

* M. Shulman, _Framed bicategories and monoidal fibrations_, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2),
  Example 2.4 (Example 2.3 in the published version).
-/

public section

namespace TauCeti.Span

open CategoryTheory

section Examples

/-- The span {name}`PUnit` $`\leftarrow` {lean}`ULift Bool` $`\to` {name}`PUnit` in
{forward_lean}`Type u`. -/
@[expose, implicit_reducible, simps]
def boolSpan : Span (⊤ : MorphismProperty (Type u)) ⊤ PUnit.{u + 1} PUnit.{u + 1} where
  apex := ULift.{u} Bool
  l := ↾fun _ ↦ PUnit.unit
  r := ↾fun _ ↦ PUnit.unit
  wl := trivial
  wr := trivial

/-- Globular endomorphisms of {name}`boolSpan` in {forward_lean}`Type u` are in bijection with
{lean}`Bool → Bool`. -/
@[expose, simps! apply symm_apply_hom]
def boolSpanEndEquiv : (boolSpan.{u} ⟶ boolSpan.{u}) ≃ (Bool → Bool) where
  toFun φ b := (φ.hom ⟨b⟩).down
  invFun f := { hom := ↾fun x ↦ ⟨f x.down⟩ }
  left_inv φ := by ext ⟨b⟩; rfl
  right_inv f := rfl

lemma not_subsingleton_boolSpan_end : ¬ Subsingleton (boolSpan.{u} ⟶ boolSpan.{u}) := by
  intro h
  have h1 : (boolSpanEndEquiv.{u}.symm (fun _ ↦ true)) =
      (boolSpanEndEquiv.{u}.symm (fun _ ↦ false)) := Subsingleton.elim _ _
  have h2 := congrFun (congrArg boolSpanEndEquiv.{u} h1) true
  exact Bool.noConfusion h2

/-- The category of spans from {name}`PUnit` to {name}`PUnit` in {forward_lean}`Type u` is not thin.
-/
theorem not_isThin_span_type :
    ¬ Quiver.IsThin (Span (⊤ : MorphismProperty (Type u)) ⊤ PUnit.{u + 1} PUnit.{u + 1}) :=
  fun _ ↦ not_subsingleton_boolSpan_end.{u} inferInstance

/-- The product span $`X \leftarrow X \times Y \to Y` in {forward_lean}`Type u`. -/
@[expose, implicit_reducible, simps!]
def prodSpan (X Y : Type u) : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y :=
  (Limits.Types.binaryProductCone X Y).toSpan

/-- The product span is terminal in the category of spans with fixed endpoints. -/
def isTerminalProdSpan (X Y : Type u) : Limits.IsTerminal (prodSpan X Y) :=
  Limits.BinaryFan.IsLimit.isTerminalToSpan (Limits.Types.binaryProductLimit X Y)

/-- Any span $`X \leftarrow S \to Y` in {forward_lean}`Type u` has at most one morphism to
{lean}`prodSpan X Y`. -/
instance _root_.CategoryTheory.Span.subsingleton_hom_prodSpan {X Y : Type u}
    (S : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y) :
    Subsingleton (S ⟶ TauCeti.Span.prodSpan X Y) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  exact (isTerminalProdSpan X Y).hom_ext φ ψ

/-- The canonical map from a span of types to the product span pairs its two legs. -/
@[expose, simps! hom]
def _root_.CategoryTheory.Span.toProdSpan {X Y : Type u}
    (S : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y) : S ⟶ prodSpan X Y :=
  S.toBinaryFan (Limits.Types.binaryProductLimit X Y)

/-- The product span $`X \leftarrow X \times Y \to Y` has a unique globular endomorphism (the
identity). -/
@[instance_reducible]
noncomputable def uniqueEndProdSpan (X Y : Type u) :
    Unique (prodSpan X Y ⟶ prodSpan X Y) :=
  ⟨⟨𝟙 (prodSpan X Y)⟩, fun φ ↦ (isTerminalProdSpan X Y).hom_ext φ _⟩

end Examples

end TauCeti.Span
