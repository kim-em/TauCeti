/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending linear maps along short exact sequences of modules

Let $`S : 0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` be a
short exact sequence of modules over a ring $`R`. If $`\operatorname{Ext}^1(X_3, Y) = 0`, every
linear map $`X_1 \longrightarrow Y` extends along $`X_1 \longrightarrow X_2`; conversely, when
$`X_2` is projective, this extension property gives $`\operatorname{Ext}^1(X_3, Y) = 0`. These are
the linear-map forms of
{name}`CategoryTheory.ShortComplex.ShortExact.exists_f_comp_eq_of_ext_eq_zero` and
{name}`CategoryTheory.ShortComplex.ShortExact.ext_eq_zero_of_exists_f_comp_eq`, stated as the
equation $`\psi \circ f = \varphi` of linear maps (composed with {name}`LinearMap.comp`), where
$`f` is the underlying linear map of $`X_1 \longrightarrow X_2`, for use with the linear-algebra
API.

## Main results

* {forward}`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_comp_eq_of_ext_eq_zero`
* {forward}`CategoryTheory.ShortComplex.ShortExact.moduleCat_ext_eq_zero_of_exists_comp_eq`
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R] [HasExt.{w} (ModuleCat.{v} R)] {S : ShortComplex (ModuleCat.{v} R)}
  (hS : S.ShortExact) {Y : ModuleCat.{v} R}
include hS

/-- If $`\operatorname{Ext}^1(X_3, Y) = 0` (with $`X_3` the third object of $`S`), every linear map
{lean}`S.X₁ ⟶ Y` extends along {lean}`S.f`. -/
lemma moduleCat_exists_comp_eq_of_ext_eq_zero (h : ∀ x : Ext.{w} S.X₃ Y 1, x = 0)
    (φ : S.X₁ →ₗ[R] Y) : ∃ ψ : S.X₂ →ₗ[R] Y, ψ ∘ₗ S.f.hom = φ := by
  obtain ⟨g, hg⟩ := hS.exists_f_comp_eq_of_ext_eq_zero h (ModuleCat.ofHom φ)
  exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩

/-- If {lean}`S.X₂` is projective and every linear map {lean}`S.X₁ ⟶ Y` extends along {lean}`S.f`,
then $`\operatorname{Ext}^1(X_3, Y) = 0` (with $`X_3` the third object of $`S`). -/
lemma moduleCat_ext_eq_zero_of_exists_comp_eq [Projective S.X₂]
    (h : ∀ φ : S.X₁ →ₗ[R] Y, ∃ ψ : S.X₂ →ₗ[R] Y, ψ ∘ₗ S.f.hom = φ) (x : Ext.{w} S.X₃ Y 1) :
    x = 0 :=
  hS.ext_eq_zero_of_exists_f_comp_eq (fun φ ↦
    let ⟨ψ, hψ⟩ := h φ.hom; ⟨ModuleCat.ofHom ψ, ModuleCat.hom_ext hψ⟩) x

end CategoryTheory.ShortComplex.ShortExact
