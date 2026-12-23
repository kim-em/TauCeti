/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Correspondence
public import TauCeti.CategoryTheory.Bicategory.Span.Iterate
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactified correspondences and their projections

The pair map $`\overline{C} \to \overline{X} \times_S \overline{X}` of a compactified correspondence
consists of two projections $`\overline{C} \to \overline{X}`. This file constructs a compactified
correspondence from its projections. These are two maps over $`S`, the first of them proper, with an
open immersion of $`C` into $`\overline{C}` that extends $`p_1` and $`p_2` and whose image is the
locus that both projections send into $`X`.

The correspondence $`X \leftarrow C \to X` and the two projections
$`\overline{X} \leftarrow \overline{C} \to \overline{X}` are spans of schemes. The inclusion of $`C`
into $`\overline{C}` is a map of spans over the inclusion of $`X` into
{name (full := TauCeti.Compactification.Xbar)}`Xbar`.

## Main definitions

* {forward}`TauCeti.CorrespondenceCompactification.ofProjections`: the compactified correspondence
  with two given projections.
* {forward}`TauCeti.CorrespondenceCompactification.spanHom`: the inclusion of a correspondence in
  its compactification, as a map of spans.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.CorrespondenceCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p₁ p₂ : C ⟶ X} {hp : p₁ ≫ f = p₂ ≫ f}

section OfProjections

variable (K : Compactification f) {Cbar : Scheme.{u}} {a₁ a₂ : Cbar ⟶ K.Xbar}
  (ha : a₁ ≫ K.p = a₂ ≫ K.p) [IsProper a₁] {i : C ⟶ Cbar} [IsOpenImmersion i]
  (h₁ : i ≫ a₁ = p₁ ≫ K.j) (h₂ : i ≫ a₂ = p₂ ≫ K.j)
  (hi : i.opensRange = a₁ ⁻¹ᵁ K.j.opensRange ⊓ a₂ ⁻¹ᵁ K.j.opensRange)

/-- The compactified correspondence with space {lean}`K` and projections {lean}`a₁` and {lean}`a₂`,
two maps over {lean}`S` of which the first is proper. The inclusion of the correspondence is an open
immersion that extends {lean}`p₁` and {lean}`p₂` and whose image is the locus that both projections
send into {lean}`X`. -/
-- The space and the ambient scheme must compute in the types of the projections.
@[expose, implicit_reducible]
noncomputable def ofProjections : CorrespondenceCompactification p₁ p₂ hp where
  space := K
  ambient := Cbar
  pairMap := pullback.lift a₁ a₂ ha
  j := i
  isPullback := by
    refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
    · apply pullback.hom_ext <;> simp [h₁, h₂]
    · rw [Compactification.prod_opensRange, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
        ← Scheme.Hom.comp_preimage, pullback.lift_fst, pullback.lift_snd, hi]
  isProper_pairMap := by
    have : IsProper (pullback.lift a₁ a₂ ha ≫ pullback.fst K.p K.p) := by rwa [pullback.lift_fst]
    exact IsProper.of_comp _ (pullback.fst K.p K.p)

@[simp]
theorem ofProjections_space : (ofProjections (hp := hp) K ha h₁ h₂ hi).space = K :=
  rfl

@[simp]
theorem ofProjections_ambient : (ofProjections (hp := hp) K ha h₁ h₂ hi).ambient = Cbar :=
  rfl

@[simp]
theorem ofProjections_pairMap :
    (ofProjections (hp := hp) K ha h₁ h₂ hi).pairMap = pullback.lift a₁ a₂ ha :=
  rfl

@[simp]
theorem ofProjections_j : (ofProjections (hp := hp) K ha h₁ h₂ hi).j = i :=
  rfl

@[simp]
theorem ofProjections_fst : (ofProjections (hp := hp) K ha h₁ h₂ hi).fst = a₁ := by
  rw [← pairMap_fst, ofProjections_pairMap]
  exact pullback.lift_fst _ _ _

@[simp]
theorem ofProjections_snd : (ofProjections (hp := hp) K ha h₁ h₂ hi).snd = a₂ := by
  rw [← pairMap_snd, ofProjections_pairMap]
  exact pullback.lift_snd _ _ _

end OfProjections

section Span

variable (A : CorrespondenceCompactification p₁ p₂ hp)

/-- The inclusion of a correspondence in its compactification, as a map from the span $`(p_1, p_2)`
to the span of the two projections over the inclusion of {lean}`X` in its compactification. -/
@[expose, implicit_reducible, simps]
noncomputable def spanHom :
    Span.FramedHom (Span.ofLegs p₁ p₂) (Span.ofLegs A.fst A.snd) A.space.j A.space.j where
  hom := A.j
  hom_l := A.j_fst
  hom_r := A.j_snd

instance (n : ℕ) : IsProper ((Span.ofLegs A.fst A.snd).iterate n).l :=
  Span.iterate_l_mem (P := @IsProper) _ (inferInstanceAs (IsProper A.fst)) n

instance : IsOpenImmersion A.spanHom.hom :=
  inferInstanceAs (IsOpenImmersion A.j)

instance (n : ℕ) : IsOpenImmersion (A.spanHom.iterate n).hom := by
  induction n with
  | zero => exact inferInstanceAs (IsOpenImmersion A.space.j)
  | succ n ih => rw [Span.FramedHom.iterate_succ_hom]; infer_instance

end Span

end TauCeti.CorrespondenceCompactification
