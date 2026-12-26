/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.Artinian.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely presented smooth representations

Let $`G` be a topological group and $`A` a commutative ring. A representation $`\rho` of $`G` on an
$`A`-module $`V` is _finitely presented in the smooth sense_
({forward}`Representation.IsFinitelyPresented`) when there are compact open subgroups $`U_1, U_2` of
$`G`, smooth representations $`W_1, W_2` of $`U_1, U_2` on $`A`-modules of finite length, and an
exact sequence of representations of $`G`
$`c-\operatorname{Ind}_{U_1}^G W_1 \to c-\operatorname{Ind}_{U_2}^G W_2 \to V \to 0`.

This is the finiteness notion of Colmez–Dospinescu–Nizioł and Shotton for smooth torsion
representations of $`p`-adic groups over the integers $`\mathcal{O}` of a finite extension of
$`\mathbb{Q}_p`. It is not finite presentation over the group algebra $`A[G]`: for
$`G = \mathbb{Q}_p` and $`A = \mathbb{F}_p`, the representation
$`\mathbb{F}_p[\mathbb{Q}_p / \mathbb{Z}_p] = c-\operatorname{Ind}_{\mathbb{Z}_p}^{\mathbb{Q}_p} \mathbb{F}_p`
is finitely presented in the smooth sense, while the kernel of
$`\mathbb{F}_p[\mathbb{Q}_p] \to \mathbb{F}_p[\mathbb{Q}_p / \mathbb{Z}_p]` is not finitely
generated. The coefficient modules $`W_1, W_2` are taken in the universe of $`A`, as every module of
finite length is isomorphic to a quotient of $`A^n`.

A finitely presented representation is a quotient of a compact induction of a smooth finite-length
module ({forward}`Representation.IsFinitelyPresented.exists_surjective`). Hence it is smooth,
finitely generated over $`A[G]` (by {name}`Representation.finite_asModule_compactInduction`) and,
over a domain that is not a field such as $`\mathcal{O}`, torsion, since a module of finite length
over such a ring is torsion and so is every compact induction of a torsion module
({name}`Representation.isTorsion_compactInduction`).

## Main definitions

* {forward}`Representation.IsFinitelyPresented` of $`\rho`: $`\rho` is the cokernel of an
  intertwining map between compact inductions from compact open subgroups of smooth
  representations of finite length.

## Main results

* {forward}`Representation.isFinitelyPresented_compactInduction`: compact induction of a smooth
  finite-length representation of a compact open subgroup is finitely presented.
* {forward}`Representation.isFinitelyPresented_of_subsingleton`: if $`G` has a compact open
  subgroup, the zero representation is finitely presented.
* {forward}`Representation.IsFinitelyPresented.of_equiv`,
  {forward}`Representation.Equiv.isFinitelyPresented_iff`: equivalent representations are finitely
  presented together.
* {forward}`Representation.IsFinitelyPresented.isSmooth`,
  {forward}`Representation.IsFinitelyPresented.finite_asModule`,
  {forward}`Representation.IsFinitelyPresented.isTorsion`: a finitely presented representation is
  smooth, finitely generated over $`A[G]`, and, over a domain that is not a field, torsion.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
* J. Shotton, _The category of finitely presented smooth mod p representations of GL₂(F)_,
  Documenta Mathematica 25 (2020), 143–157, Definition 2.3.
-/

public section

open scoped MonoidAlgebra

universe u v w

namespace Representation

variable {A : Type u} {G : Type v} {V : Type w} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {ρ : Representation A G V}

variable (ρ) in
/-- A representation is *finitely presented* in the smooth sense when it is the cokernel of an
intertwining map $`c-\operatorname{Ind}_{U_1}^G W_1 \to c-\operatorname{Ind}_{U_2}^G W_2` between
compact inductions from compact open subgroups $`U_1, U_2` of smooth representations $`W_1, W_2` on
{lean}`A`-modules of finite length. This is not finite presentation over the group algebra $`A[G]`.
-/
@[expose] def IsFinitelyPresented : Prop :=
  ∃ (U₁ U₂ : OpenSubgroup G) (W₁ : TauCeti.SmoothRep.{u} A (U₁ : Subgroup G))
    (W₂ : TauCeti.SmoothRep.{u} A (U₂ : Subgroup G)),
    IsCompact (U₁ : Set G) ∧ IsCompact (U₂ : Set G) ∧
      IsFiniteLength A W₁.obj.V ∧ IsFiniteLength A W₂.obj.V ∧
      ∃ (f : IntertwiningMap W₁.obj.ρ.compactInduction.toRepresentation
          W₂.obj.ρ.compactInduction.toRepresentation)
        (g : IntertwiningMap W₂.obj.ρ.compactInduction.toRepresentation ρ),
        Function.Exact f g ∧ Function.Surjective g

/-- *Compact inductions of finite length are finitely presented.* Compact induction from a
compact open subgroup of a smooth representation on an {lean}`A`-module of finite length is finitely
presented, with the zero map as relations. -/
theorem isFinitelyPresented_compactInduction {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {W : Type u} [AddCommGroup W] [Module A W] (σ : Representation A (U : Subgroup G) W)
    [IsSmooth σ] (hW : IsFiniteLength A W) :
    IsFinitelyPresented σ.compactInduction.toRepresentation := by
  refine ⟨U, U, TauCeti.SmoothRep.of σ, TauCeti.SmoothRep.of σ, hU, hU, hW, hW, 0,
    IntertwiningMap.id _, fun y ↦ ?_, Function.surjective_id⟩
  simp only [IntertwiningMap.id_apply, IntertwiningMap.coe_zero, Set.range_zero,
    Set.mem_singleton_iff]

/-- If {lean}`G` has a compact open subgroup, the zero representation is finitely presented, as the
compact induction of the zero module. -/
theorem isFinitelyPresented_of_subsingleton [Subsingleton V]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) : IsFinitelyPresented ρ := by
  obtain ⟨U, hU⟩ := hG
  let W : TauCeti.SmoothRep.{u} A (U : Subgroup G) :=
    TauCeti.SmoothRep.of (trivial A (U : Subgroup G) PUnit.{u + 1})
  have : Subsingleton W.obj.ρ.compactInduction.toSubmodule :=
    ⟨fun x y ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
  have hW : IsFiniteLength A W.obj.V := .of_subsingleton
  refine ⟨U, U, W, W, hU, hU, hW, hW, 0, 0, fun y ↦ ?_, fun v ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- A representation equivalent to a finitely presented one is finitely presented. -/
theorem IsFinitelyPresented.of_equiv {V' : Type*} [AddCommMonoid V'] [Module A V']
    {σ : Representation A G V'} (h : IsFinitelyPresented ρ) (e : Equiv ρ σ) :
    IsFinitelyPresented σ := by
  obtain ⟨U₁, U₂, W₁, W₂, hU₁, hU₂, hW₁, hW₂, f, g, hfg, hg⟩ := h
  refine ⟨U₁, U₂, W₁, W₂, hU₁, hU₂, hW₁, hW₂, f, e.toIntertwiningMap.comp g, fun y ↦ ?_,
    e.surjective.comp hg⟩
  rw [← hfg y, IntertwiningMap.comp_apply]
  exact e.map_eq_zero_iff

/-- Equivalent representations are finitely presented together. -/
theorem Equiv.isFinitelyPresented_iff {V' : Type*} [AddCommMonoid V'] [Module A V']
    {σ : Representation A G V'} (e : Equiv ρ σ) :
    IsFinitelyPresented ρ ↔ IsFinitelyPresented σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

namespace IsFinitelyPresented

/-- A finitely presented representation is a quotient of a compact induction from a compact open
subgroup of a smooth representation of finite length. -/
theorem exists_surjective (h : IsFinitelyPresented ρ) :
    ∃ (U : OpenSubgroup G) (W : TauCeti.SmoothRep.{u} A (U : Subgroup G)),
      IsCompact (U : Set G) ∧ IsFiniteLength A W.obj.V ∧
        ∃ g : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective g := by
  obtain ⟨_, U, _, W, -, hU, -, hW, -, g, -, hg⟩ := h
  exact ⟨U, W, hU, hW, g, hg⟩

/-- A finitely presented representation is smooth. -/
theorem isSmooth (h : IsFinitelyPresented ρ) : IsSmooth ρ := by
  obtain ⟨_, _, -, -, g, hg⟩ := h.exists_surjective
  exact IsSmooth.of_surjective g hg

/-- A finitely presented representation is finitely generated over the group algebra $`A[G]`. -/
theorem finite_asModule (h : IsFinitelyPresented ρ) : Module.Finite A[G] ρ.asModule := by
  obtain ⟨U, W, -, hW, g, hg⟩ := h.exists_surjective
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  have := finite_asModule_compactInduction U.isOpen W.obj.ρ
  exact finite_asModule_of_surjective g hg

/-- Over a domain that is not a field, such as the integers of a finite extension of
$`\mathbb{Q}_p`, a finitely presented representation is torsion. -/
theorem isTorsion [IsDomain A] (hA : ¬IsField A) (h : IsFinitelyPresented ρ) :
    Module.IsTorsion A V := by
  obtain ⟨U, W, -, hW, g, hg⟩ := h.exists_surjective
  have : IsArtinian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).2
  exact (isTorsion_compactInduction U.isOpen W.obj.ρ
    (Module.isTorsion_of_isArtinian hA)).of_surjective (f := g.toLinearMap) hg

end IsFinitelyPresented

end Representation
