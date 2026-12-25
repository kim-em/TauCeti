/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GeneratingVector.PresentedGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Generating vectors are surface-kernel epimorphisms

A _surface-kernel epimorphism_ of signature $`\sigma = (h; m_1, \dots, m_r)` onto a group $`G` is a
surjective homomorphism $`\varphi` from {name}`TauCeti.SignatureGroup` $`\sigma` to $`G` under which
each peripheral generator {name}`TauCeti.SignatureGroup.C` $`j` keeps its full order $`m_j`.
Classically, when $`\sigma` is hyperbolic and $`G` is finite, the kernel of such a $`\varphi` is a
torsion-free subgroup of finite index of the Fuchsian group of signature $`\sigma`, hence the
fundamental group of a compact surface on which $`G` acts with quotient signature $`\sigma`; that
theorem is not proved here.

This file shows that these epimorphisms are exactly the generating vectors of $`G` with signature
$`\sigma`, read off by evaluation on the distinguished generators {name}`TauCeti.SignatureGroup.A`
$`i`, {name}`TauCeti.SignatureGroup.B` $`i`, {name}`TauCeti.SignatureGroup.C` $`j`. The universal
property {name}`TauCeti.SignatureGroup.homEquiv` turns the product relation and the power relations
of a generating vector into a homomorphism; the generation condition becomes surjectivity through
{name}`TauCeti.SignatureGroup.range_eq_closure`, and the exact orders of the branch entries are the
exact orders of the images of the {name}`TauCeti.SignatureGroup.C` $`j`. Transport along
isomorphisms, the action of {name}`MulAut` $`G` and simultaneous conjugation on generating vectors
become post-composition with group isomorphisms.

## Main definitions

* {forward}`TauCeti.SurfaceKernelHom` $`G` $`\sigma`: the surjective homomorphisms from
  {name}`TauCeti.SignatureGroup` $`\sigma` to $`G` with
  $`\operatorname{orderOf}(\varphi(C(j))) = m_j` for every $`j`.
* {forward}`TauCeti.SurfaceKernelHom.map`, {forward}`TauCeti.SurfaceKernelHom.mapEquiv`:
  post-composition with a group isomorphism, giving the action of {name}`MulAut` $`G` and the action
  of $`G` by conjugation on {forward}`TauCeti.SurfaceKernelHom` $`G` $`\sigma`.
* {forward}`TauCeti.GenVector.surfaceKernelHomEquiv`: the equivalence between generating vectors and
  surface-kernel epimorphisms, whose inverse is evaluation on {name}`TauCeti.SignatureGroup.A` $`i`,
  {name}`TauCeti.SignatureGroup.B` $`i` and {name}`TauCeti.SignatureGroup.C` $`j`.

## Main results

* {forward}`TauCeti.GenVector.surfaceKernelHom_correspondence`: generating vectors correspond
  bijectively to surface-kernel epimorphisms by evaluation on the distinguished generators.
* {forward}`TauCeti.GenVector.surfaceKernelHomEquiv_map`,
  {forward}`TauCeti.GenVector.surfaceKernelHomEquiv_smul`: the correspondence intertwines transport
  along isomorphisms, and hence the actions of {name}`MulAut` $`G` and of $`G` by simultaneous
  conjugation.

## References

* T. Breuer, _Characters and Automorphism Groups of Compact Riemann Surfaces_, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, Theorem 3.2 and §3.3.
* S. A. Broughton, _Classifying finite group actions on surfaces of low genus_, J. Pure Appl.
  Algebra 69 (1991), §§1–2.
-/

public section

namespace TauCeti

open SignatureGroup

/-- A *surface-kernel epimorphism* of signature {lean}`σ` onto {lean}`G`: a surjective homomorphism
from the signature group {lean}`SignatureGroup σ` to {lean}`G` sending each peripheral generator
{forward_lean}`C j` to an element of order exactly {lean}`σ.m` $`j`. These are the epimorphisms
whose kernels, for hyperbolic {lean}`σ` and finite {lean}`G`, are the surface groups uniformizing
surfaces with a {lean}`G`-action of signature {lean}`σ`. -/
abbrev SurfaceKernelHom (G : Type*) [Group G] (σ : Signature) : Type _ :=
  { φ : SignatureGroup σ →* G // Function.Surjective φ ∧ ∀ j, orderOf (φ (C j)) = σ.m j }

namespace SurfaceKernelHom

variable {G H K : Type*} [Group G] [Group H] [Group K] {σ : Signature}

/-- A surface-kernel epimorphism is surjective. -/
theorem surjective (φ : SurfaceKernelHom G σ) : Function.Surjective φ.val :=
  φ.property.1

/-- A surface-kernel epimorphism sends {lean}`C j` to an element of order exactly {lean}`σ.m j`. -/
@[simp]
theorem orderOf_C (φ : SurfaceKernelHom G σ) (j : Fin σ.r) : orderOf (φ.val (C j)) = σ.m j :=
  φ.property.2 j

/-- Surface-kernel epimorphisms agree if they agree on the distinguished generators. -/
@[ext]
theorem ext {φ ψ : SurfaceKernelHom G σ} (ha : ∀ i, φ.val (A i) = ψ.val (A i))
    (hb : ∀ i, φ.val (B i) = ψ.val (B i)) (hc : ∀ j, φ.val (C j) = ψ.val (C j)) : φ = ψ :=
  Subtype.ext (hom_ext ha hb hc)

/-! ### Transport along isomorphisms -/

/-- The surface-kernel epimorphism obtained by post-composing with a group isomorphism. -/
def map (e : G ≃* H) (φ : SurfaceKernelHom G σ) : SurfaceKernelHom H σ :=
  ⟨e.toMonoidHom.comp φ.val, e.surjective.comp φ.surjective, fun j => by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.orderOf_eq, φ.orderOf_C]⟩

@[simp]
theorem map_apply (e : G ≃* H) (φ : SurfaceKernelHom G σ) (x : SignatureGroup σ) :
    (φ.map e).val x = e (φ.val x) := (rfl)

@[simp]
theorem map_refl (φ : SurfaceKernelHom G σ) : φ.map (MulEquiv.refl G) = φ := by
  ext <;> simp

@[simp]
theorem map_map (e : G ≃* H) (f : H ≃* K) (φ : SurfaceKernelHom G σ) :
    (φ.map e).map f = φ.map (e.trans f) := by
  ext <;> simp

/-- Post-composition with a group isomorphism is an equivalence of the types of surface-kernel
epimorphisms. -/
def mapEquiv (e : G ≃* H) : SurfaceKernelHom G σ ≃ SurfaceKernelHom H σ where
  toFun := map e
  invFun := map e.symm
  left_inv φ := by simp
  right_inv φ := by simp

@[simp]
theorem mapEquiv_apply (e : G ≃* H) (φ : SurfaceKernelHom G σ) : mapEquiv e φ = φ.map e := (rfl)

@[simp]
theorem mapEquiv_symm (e : G ≃* H) :
    (mapEquiv e).symm = (mapEquiv e.symm : SurfaceKernelHom H σ ≃ _) :=
  (rfl)

/-! ### The action of the automorphism group and simultaneous conjugation -/

/-- {lean}`MulAut G` acts on the surface-kernel epimorphisms onto {lean}`G` by post-composition. -/
instance : MulAction (MulAut G) (SurfaceKernelHom G σ) where
  smul α φ := φ.map α
  one_smul _ := map_refl _
  mul_smul _ _ _ := (map_map _ _ _).symm

theorem mulAut_smul_def (α : MulAut G) (φ : SurfaceKernelHom G σ) : α • φ = φ.map α := (rfl)

@[simp]
theorem mulAut_smul_apply (α : MulAut G) (φ : SurfaceKernelHom G σ) (x : SignatureGroup σ) :
    (α • φ).val x = α (φ.val x) := (rfl)

/-- {lean}`G` acts on the surface-kernel epimorphisms onto {lean}`G` by conjugation of the values,
through the inner automorphisms:
{lean}`∀ (g : G) (φ : SurfaceKernelHom G σ), g • φ = MulAut.conj g • φ`. -/
instance : MulAction G (SurfaceKernelHom G σ) := MulAction.compHom _ MulAut.conj

@[simp]
theorem mulAut_conj_smul (g : G) (φ : SurfaceKernelHom G σ) : MulAut.conj g • φ = g • φ := (rfl)

@[simp]
theorem smul_apply (g : G) (φ : SurfaceKernelHom G σ) (x : SignatureGroup σ) :
    (g • φ).val x = g * φ.val x * g⁻¹ := (rfl)

/-- Transport along an isomorphism {lean}`e` intertwines conjugation by {lean}`g` and by
{lean}`e g`. -/
@[simp]
theorem map_smul (e : G ≃* H) (g : G) (φ : SurfaceKernelHom G σ) :
    (g • φ).map e = e g • φ.map e := by
  ext <;> simp

end SurfaceKernelHom

namespace GenVector

variable {G H : Type*} [Group G] [Group H] {σ : Signature}

/-- Evaluation on the distinguished generators {forward_lean}`A i`, {forward_lean}`B i`,
{forward_lean}`C j` identifies surface-kernel epimorphisms of signature {lean}`σ` onto {lean}`G`
with generating vectors of {lean}`G` with signature {lean}`σ`. The forward map is the homomorphism
of {name}`TauCeti.SignatureGroup.homEquiv` sending the generators to the entries of the vector. -/
def surfaceKernelHomEquiv : GenVector G σ ≃ SurfaceKernelHom G σ where
  toFun v :=
    ⟨homEquiv.symm
        { a := v.a
          b := v.b
          c := v.c
          surface_relation := v.rel
          c_pow := fun j => v.orderOf_c j ▸ pow_orderOf_eq_one (v.c j) },
      MonoidHom.range_eq_top.1 (by
        simpa only [range_eq_closure, homEquiv_symm_apply_A, homEquiv_symm_apply_B,
          homEquiv_symm_apply_C] using v.closure_eq_top),
      fun j => by rw [homEquiv_symm_apply_C, v.orderOf_c]⟩
  invFun φ :=
    { a := fun i => φ.val (A i)
      b := fun i => φ.val (B i)
      c := fun j => φ.val (C j)
      rel := by
        simpa only [homEquiv_apply_a, homEquiv_apply_b, funext (homEquiv_apply_c φ.val)] using
          (homEquiv φ.val).surface_relation
      orderOf_c := φ.orderOf_C
      closure_eq_top := by rw [← range_eq_closure, MonoidHom.range_eq_top]; exact φ.surjective }
  left_inv v := by
    ext <;> simp only [homEquiv_symm_apply_A, homEquiv_symm_apply_B, homEquiv_symm_apply_C]
  right_inv φ := by
    ext <;> simp only [homEquiv_symm_apply_A, homEquiv_symm_apply_B, homEquiv_symm_apply_C]

@[simp]
theorem surfaceKernelHomEquiv_apply_A (v : GenVector G σ) (i : Fin σ.h) :
    (surfaceKernelHomEquiv v).val (A i) = v.a i :=
  homEquiv_symm_apply_A _ i

@[simp]
theorem surfaceKernelHomEquiv_apply_B (v : GenVector G σ) (i : Fin σ.h) :
    (surfaceKernelHomEquiv v).val (B i) = v.b i :=
  homEquiv_symm_apply_B _ i

@[simp]
theorem surfaceKernelHomEquiv_apply_C (v : GenVector G σ) (j : Fin σ.r) :
    (surfaceKernelHomEquiv v).val (C j) = v.c j :=
  homEquiv_symm_apply_C _ j

@[simp]
theorem surfaceKernelHomEquiv_symm_apply_a (φ : SurfaceKernelHom G σ) (i : Fin σ.h) :
    (surfaceKernelHomEquiv.symm φ).a i = φ.val (A i) := (rfl)

@[simp]
theorem surfaceKernelHomEquiv_symm_apply_b (φ : SurfaceKernelHom G σ) (i : Fin σ.h) :
    (surfaceKernelHomEquiv.symm φ).b i = φ.val (B i) := (rfl)

@[simp]
theorem surfaceKernelHomEquiv_symm_apply_c (φ : SurfaceKernelHom G σ) (j : Fin σ.r) :
    (surfaceKernelHomEquiv.symm φ).c j = φ.val (C j) := (rfl)

/-- Generating vectors of {lean}`G` with signature {lean}`σ` correspond bijectively to
surface-kernel epimorphisms {lean}`SignatureGroup σ →* G`, by an equivalence under which each vector
is the tuple of values of its epimorphism on the distinguished generators {forward_lean}`A i`,
{forward_lean}`B i`, {forward_lean}`C j`. -/
theorem surfaceKernelHom_correspondence (G : Type*) [Group G] (σ : Signature) :
    ∃ e : GenVector G σ ≃ SurfaceKernelHom G σ,
      (∀ v i, (e v).val (A i) = v.a i) ∧ (∀ v i, (e v).val (B i) = v.b i) ∧
        ∀ v j, (e v).val (C j) = v.c j :=
  ⟨surfaceKernelHomEquiv, surfaceKernelHomEquiv_apply_A, surfaceKernelHomEquiv_apply_B,
    surfaceKernelHomEquiv_apply_C⟩

/-- A finite group has only finitely many surface-kernel epimorphisms of each signature. -/
instance [Finite G] :
    Finite (SurfaceKernelHom G σ) :=
  Finite.of_equiv _ surfaceKernelHomEquiv

/-- The correspondence intertwines transport of generating vectors along an isomorphism with
post-composition of epimorphisms. -/
@[simp]
theorem surfaceKernelHomEquiv_map (e : G ≃* H) (v : GenVector G σ) :
    surfaceKernelHomEquiv (v.map e) = (surfaceKernelHomEquiv v).map e := by
  ext <;> simp

/-- The inverse of the correspondence intertwines post-composition of epimorphisms with transport
of generating vectors along an isomorphism. -/
@[simp]
theorem surfaceKernelHomEquiv_symm_map (e : G ≃* H) (φ : SurfaceKernelHom G σ) :
    surfaceKernelHomEquiv.symm (φ.map e) = (surfaceKernelHomEquiv.symm φ).map e := by
  ext <;> simp

/-- The correspondence is equivariant for the actions of {lean}`MulAut G`. -/
@[simp]
theorem surfaceKernelHomEquiv_mulAut_smul (α : MulAut G) (v : GenVector G σ) :
    surfaceKernelHomEquiv (α • v) = α • surfaceKernelHomEquiv v :=
  surfaceKernelHomEquiv_map α v

/-- The correspondence is equivariant for simultaneous conjugation. -/
@[simp]
theorem surfaceKernelHomEquiv_smul (g : G) (v : GenVector G σ) :
    surfaceKernelHomEquiv (g • v) = g • surfaceKernelHomEquiv v :=
  surfaceKernelHomEquiv_map (MulAut.conj g) v

/-- The inverse of the correspondence is equivariant for the actions of {lean}`MulAut G`. -/
@[simp]
theorem surfaceKernelHomEquiv_symm_mulAut_smul (α : MulAut G) (φ : SurfaceKernelHom G σ) :
    surfaceKernelHomEquiv.symm (α • φ) = α • surfaceKernelHomEquiv.symm φ :=
  surfaceKernelHomEquiv_symm_map α φ

/-- The inverse of the correspondence is equivariant for simultaneous conjugation. -/
@[simp]
theorem surfaceKernelHomEquiv_symm_smul (g : G) (φ : SurfaceKernelHom G σ) :
    surfaceKernelHomEquiv.symm (g • φ) = g • surfaceKernelHomEquiv.symm φ :=
  surfaceKernelHomEquiv_symm_map (MulAut.conj g) φ

/-! ### Examples -/

/-- When `σ` has a branch point, the trivial homomorphism is not a surface-kernel epimorphism:
it satisfies the power relations, but sends `C j` to `1`, of order `1 < σ.m j`. -/
example (φ : SurfaceKernelHom G σ) (hr : 0 < σ.r) : φ.val ≠ 1 := fun h => by
  have := φ.orderOf_C ⟨0, hr⟩
  rw [h, MonoidHom.one_apply, orderOf_one] at this
  have := σ.two_le ⟨0, hr⟩
  omega

end GenVector

end TauCeti
