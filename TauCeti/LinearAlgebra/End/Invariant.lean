/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.Prod.Shear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Submodule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms on invariant subspaces and quotients

For an endomorphism $`g` of a module $`M` and a $`g`-invariant submodule $`W` (an element of
Mathlib's {name}`Module.End.invtSubmodule` of $`g`), $`g` induces endomorphisms of $`W` and of
$`M / W`. A map intertwining two endomorphisms pulls invariant submodules back to invariant
submodules, and over any ring it matches the invariant submodules containing its kernel with those
in its range. The annihilator of a $`g`-invariant subspace is invariant under the transpose of $`g`.

The block upper triangular endomorphism {forward}`Module.End.blockTriangular` applied to $`a`, $`b`
and $`x` of $`V \times W`, the map $`(v, w) \mapsto (a v + x w, b w)`, leaves $`A \times B`
invariant when $`a` preserves $`A`, $`b` preserves $`B` and $`x` maps $`B` into $`A`.

## Main definitions

* {forward}`Module.End.invtRestrict` applied to $`g` and a proof hW of invariance,
  {forward}`Module.End.invtQuot` applied to $`g` and hW: the endomorphisms that $`g` induces on a
  $`g`-invariant submodule $`W` and on $`M / W`.
* {forward}`Module.End.invtSubmoduleEquiv` applied to $`e` and an intertwining proof he: bijection
  between the invariant submodules of $`g_1` and the invariant submodules of $`g_2` induced by an
  intertwining semilinear equivalence $`e`.

## Main results

* {forward}`Submodule.comap_mem_invtSubmodule`: the preimage of an invariant submodule under an
  intertwining map is invariant.
* {forward}`LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp`: the range of an injective
  map $`j` is $`g`-invariant exactly when $`g \circ j = j \circ a` for some endomorphism $`a` of the
  source; {forward}`LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp_of_projective` is the
  same for any $`j` with projective source.
* {forward}`LinearMap.sum_invtSubmodule_comap`: preimage under an intertwining map is a bijection
  from the invariant submodules in its range to those containing its kernel.
* {forward}`Submodule.dualAnnihilator_mem_invtSubmodule`,
  {forward}`Submodule.dualCoannihilator_mem_invtSubmodule`: annihilators exchange the submodules
  invariant under $`g` and under its transpose.
* {forward}`Module.End.prod_mem_invtSubmodule_blockTriangular`: $`A \times B` is invariant under a
  block map whose diagonal blocks preserve $`A` and $`B` and whose upper right block maps $`B` into
  $`A`.
* {forward}`Module.End.exists_sylvester_eq`: on a Fitting component $`C = \ker T` of $`g` (with $`T`
  commuting with everything that commutes with $`g`, and $`C` complementary to
  $`\operatorname{range}(T)`), the Sylvester map $`y \mapsto g|_C \circ y - y \circ g|_{V / C}` on
  $`\operatorname{Hom}(V / C, C)` is surjective.

## References

* Adapted from the file src/Lib/LocalGL/Green/HallAlgebra.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  the source's restriction and quotient endomorphisms of a stable subspace, its pullback of
  stable subspaces, its lemma on pullbacks of sums and its finiteness instance for stable
  subspaces, here
  stated for Mathlib's {name}`Module.End.invtSubmodule` and with the invariant block first. The
  annihilator lemmas are the invariance steps of the commutativity proof of the {name}`CommRing`
  instance on New.Hall there.
* Adapted from grh-lean as above: the injectivity of the Sylvester map on a Fitting component,
  from the proof of the source's lemma that a cuspidal element's characteristic polynomial is a
  power, in
  the file src/Lib/LocalGL/Green/CuspidalFunctions.lean.
-/

public section

open Module

section Semiring

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] {g : Module.End R M} {g' : Module.End R M'}

/-- The restriction of {lean}`g` to a {lean}`g`-invariant submodule {lean}`W`. -/
def Module.End.invtRestrict (g : Module.End R M) {W : Submodule R M}
    (hW : W ∈ g.invtSubmodule) : Module.End R W :=
  g.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g).1 hW)

/-- {name}`Module.End.invtRestrict` is {name}`LinearMap.restrict`. -/
theorem Module.End.invtRestrict_def {W : Submodule R M} (hW : W ∈ g.invtSubmodule) :
    g.invtRestrict hW = g.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g).1 hW) :=
  (rfl)

/-- The restriction of {lean}`g` to {lean}`W` acts as {lean}`g`. -/
@[simp]
theorem Module.End.coe_invtRestrict_apply {W : Submodule R M} (hW : W ∈ g.invtSubmodule)
    (x : W) : (g.invtRestrict hW x : M) = g x :=
  (rfl)

/-- The preimage of a {lean}`g'`-invariant submodule under a map intertwining {lean}`g` with
{lean}`g'` is {lean}`g`-invariant. -/
theorem Submodule.comap_mem_invtSubmodule (p : M →ₗ[R] M') (hp : ∀ x, p (g x) = g' (p x))
    {U : Submodule R M'} (hU : U ∈ g'.invtSubmodule) : U.comap p ∈ g.invtSubmodule :=
  (Module.End.mem_invtSubmodule _).2 fun x hx ↦ by
    simpa [hp] using (Module.End.mem_invtSubmodule _).1 hU hx

-- `g` is bound after `j` in the next two lemmas: an endomorphism is itself a `LinearMap`, so dot
-- notation on `j` would otherwise fill `g`.
/-- The range of an injective linear map {lean}`j` is invariant under {lean}`g` exactly when
$`g \circ j = j \circ a` for some endomorphism $`a` of the source, which is then the action of
{lean}`g` in the coordinates {lean}`j`. -/
theorem LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp (j : M' →ₗ[R] M)
    (hj : Function.Injective j) {g : Module.End R M} :
    LinearMap.range j ∈ g.invtSubmodule ↔ ∃ a : Module.End R M', g ∘ₗ j = j ∘ₗ a := by
  rw [Module.End.mem_invtSubmodule]
  refine ⟨fun h ↦ ?_, fun ⟨_, ha⟩ ↦ LinearMap.range_le_comap_range_of_comp_eq ha⟩
  let e := LinearEquiv.ofInjective j hj
  exact ⟨e.symm.toLinearMap ∘ₗ g.restrict h ∘ₗ e.toLinearMap, LinearMap.ext fun x ↦ by simp [e]⟩

/-- The range of a linear map {lean}`j` with projective source is invariant under {lean}`g` exactly
when $`g \circ j = j \circ a` for some endomorphism $`a` of the source. Unless {lean}`j` is
injective, $`a` need not be unique. -/
theorem LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp_of_projective
    [Module.Projective R M'] (j : M' →ₗ[R] M) {g : Module.End R M} :
    LinearMap.range j ∈ g.invtSubmodule ↔ ∃ a : Module.End R M', g ∘ₗ j = j ∘ₗ a := by
  rw [Module.End.mem_invtSubmodule]
  refine ⟨fun h ↦ ?_, fun ⟨_, ha⟩ ↦ LinearMap.range_le_comap_range_of_comp_eq ha⟩
  -- `g ∘ j` has range in that of `j`, so it factors through `j`.
  exact (TauCeti.exists_comp_eq_of_range_le (a := g ∘ₗ j) (b := j)
    (by rw [LinearMap.range_comp]; exact Submodule.map_le_iff_le_comap.2 h)).imp fun _ ha ↦ ha.symm

/-- Over a finite semiring, an endomorphism of a finite module has finitely many invariant
submodules. -/
instance Module.End.finite_invtSubmodule [Finite R] [Module.Finite R M] (g : Module.End R M) :
    Finite g.invtSubmodule :=
  _root_.Finite.of_injective _ Subtype.val_injective

end Semiring

section Ring

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {g : Module.End R M} {g' : Module.End R M'}

/-- The endomorphism of $`M / W` induced by {lean}`g`, for a {lean}`g`-invariant submodule
{lean}`W`. -/
def Module.End.invtQuot (g : Module.End R M) {W : Submodule R M}
    (hW : W ∈ g.invtSubmodule) : Module.End R (M ⧸ W) :=
  W.mapQ W g ((Module.End.mem_invtSubmodule g).1 hW)

/-- {name}`Module.End.invtQuot` is {name}`Submodule.mapQ`. -/
theorem Module.End.invtQuot_def {W : Submodule R M} (hW : W ∈ g.invtSubmodule) :
    g.invtQuot hW = W.mapQ W g ((Module.End.mem_invtSubmodule g).1 hW) :=
  (rfl)

/-- The map induced on $`M / W` sends the class of {lean}`x` to the class of {lean}`g x`. -/
@[simp]
theorem Module.End.invtQuot_mk {W : Submodule R M} (hW : W ∈ g.invtSubmodule) (x : M) :
    g.invtQuot hW (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) :=
  (rfl)

open scoped Classical in
/-- For a map {lean}`p` intertwining {lean}`g` with {lean}`g'`, preimage under {lean}`p` is a
bijection from the {lean}`g'`-invariant submodules in the range of {lean}`p` to the
{lean}`g`-invariant submodules containing the kernel of {lean}`p`. -/
theorem LinearMap.sum_invtSubmodule_comap {β : Type*} [AddCommMonoid β]
    [Fintype g.invtSubmodule] [Fintype g'.invtSubmodule]
    (p : M →ₗ[R] M') (hp : ∀ x, p (g x) = g' (p x)) (f : g.invtSubmodule → β) :
    ∑ W ∈ Finset.univ.filter (fun W : g.invtSubmodule ↦ LinearMap.ker p ≤ W.val), f W =
      ∑ U ∈ Finset.univ.filter (fun U : g'.invtSubmodule ↦ U.val ≤ LinearMap.range p),
        f ⟨_, Submodule.comap_mem_invtSubmodule p hp U.prop⟩ := by
  -- Image and preimage under `p` are inverse bijections between the two index sets.
  have h_map (W : g.invtSubmodule) : (W : Submodule R M).map p ∈ g'.invtSubmodule := by
    refine (Module.End.mem_invtSubmodule _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, (Module.End.mem_invtSubmodule _).1 W.prop hx, hp x⟩
  refine Finset.sum_nbij' (fun W ↦ ⟨_, h_map W⟩)
    (fun U ↦ ⟨_, Submodule.comap_mem_invtSubmodule p hp U.prop⟩) ?_ ?_ ?_ ?_ ?_
  · simp [LinearMap.map_le_range]
  · simp [LinearMap.ker_le_comap]
  · simp +contextual [Submodule.comap_map_eq]
  · simp +contextual [Submodule.map_comap_eq]
  · simp +contextual [Submodule.comap_map_eq]

end Ring

section Dual

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {g : Module.End R M}

/-- The annihilator of a {lean}`g`-invariant submodule is invariant under the transpose of
{lean}`g`. -/
theorem Submodule.dualAnnihilator_mem_invtSubmodule {W : Submodule R M}
    (hW : W ∈ g.invtSubmodule) : W.dualAnnihilator ∈ Module.End.invtSubmodule g.dualMap := by
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun φ hφ ↦
    (Submodule.mem_dualAnnihilator _).2 fun w hw ↦ ?_
  simpa using (Submodule.mem_dualAnnihilator _).1 hφ _
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hW w hw)

/-- The common zeros of a submodule invariant under the transpose of {lean}`g` form a
{lean}`g`-invariant submodule. -/
theorem Submodule.dualCoannihilator_mem_invtSubmodule {W : Submodule R (Dual R M)}
    (hW : W ∈ Module.End.invtSubmodule g.dualMap) : W.dualCoannihilator ∈ g.invtSubmodule := by
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun v hv ↦
    (Submodule.mem_dualCoannihilator _).2 fun φ hφ ↦ ?_
  simpa using (Submodule.mem_dualCoannihilator _).1 hv _
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hW φ hφ)

end Dual

/-! # Block upper triangular endomorphisms -/

namespace Module.End

section BlockTriangular

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- If {lean}`A` is {lean}`a`-invariant, {lean}`B` is {lean}`b`-invariant and {lean}`x` maps
{lean}`B` into {lean}`A`, then $`A \times B` is invariant under the block map
$`(v, w) \mapsto (a v + x w, b w)`. -/
theorem prod_mem_invtSubmodule_blockTriangular {a : Module.End R V} {b : Module.End R W}
    {x : W →ₗ[R] V} {A : Submodule R V} {B : Submodule R W} (hA : A ∈ a.invtSubmodule)
    (hB : B ∈ b.invtSubmodule) (hx : B ≤ A.comap x) :
    A.prod B ∈ (a.blockTriangular b x).invtSubmodule := by
  refine (mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun p hp ↦ ?_
  rw [Submodule.mem_prod] at hp ⊢
  have hA := (mem_invtSubmodule_iff_forall_mem_of_mem _).1 hA
  have hB := (mem_invtSubmodule_iff_forall_mem_of_mem _).1 hB
  exact ⟨by simpa using add_mem (hA _ hp.1) (hx hp.2), by simpa using hB _ hp.2⟩

end BlockTriangular

/-! # The Sylvester map on a Fitting component -/

section Sylvester

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Let {lean}`T` commute with every map commuting with {lean}`g`, with $`C = \ker T` complementary
to $`\operatorname{range}(T)` (a Fitting component). Then the Sylvester map
$`y \mapsto g|_C \circ y - y \circ g|_{V / C}` is injective, hence surjective. -/
theorem exists_sylvester_eq {g T : Module.End k V} {C : Submodule k V}
    (hC : C ∈ g.invtSubmodule) (hCT : LinearMap.ker T = C) (hN : IsCompl C (LinearMap.range T))
    (hT : ∀ Y : Module.End k V, Commute Y g → Commute Y T) (x : (V ⧸ C) →ₗ[k] C) :
    ∃ y : (V ⧸ C) →ₗ[k] C, g.invtRestrict hC ∘ₗ y - y ∘ₗ g.invtQuot hC = x := by
  let S : ((V ⧸ C) →ₗ[k] C) →ₗ[k] ((V ⧸ C) →ₗ[k] C) :=
    { toFun y := g.invtRestrict hC ∘ₗ y - y ∘ₗ g.invtQuot hC
      map_add' y y' := by rw [LinearMap.comp_add, LinearMap.add_comp]; abel
      map_smul' c y := by ext; simp [smul_sub] }
  suffices h_inj : Function.Injective S by
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 h_inj x
    exact ⟨y, hy⟩
  refine (injective_iff_map_eq_zero S).2 fun y hy ↦ ?_
  have hy' (v : V) : (y (Submodule.Quotient.mk (g v)) : V) = g (y (Submodule.Quotient.mk v)) := by
    have := congrArg (fun z ↦ ((z (Submodule.Quotient.mk v) : C) : V)) (sub_eq_zero.1 hy)
    simpa [S] using this.symm
  -- `y` read on `V` commutes with `g`, hence with `T`; it kills `C` and `range T`.
  let Y : Module.End k V := C.subtype ∘ₗ y ∘ₗ C.mkQ
  have hYT := hT Y (LinearMap.ext fun v ↦ by simp [Y, hy'])
  have hY : Y = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨c, hc, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hN.sup_eq_top ▸ Submodule.mem_top :
      v ∈ C ⊔ LinearMap.range T)
    have hYc : Y c = 0 := by simp [Y, (Submodule.Quotient.mk_eq_zero C).2 hc]
    have hYw : Y (T w) = 0 := by
      rw [hYT.apply_apply, ← LinearMap.mem_ker, hCT]
      exact (y (C.mkQ w)).prop
    simp [map_add, hYc, hYw]
  ext v
  simpa [Y] using LinearMap.congr_fun hY v

end Sylvester

/-- A {lean}`σ`-semilinear equivalence intertwining {lean}`g₁` and {lean}`g₂` induces a bijection
between their invariant submodules via {name}`Submodule.orderIsoMapComap`. -/
def invtSubmoduleEquiv {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R₁ V₁] [AddCommMonoid V₂] [Module R₂ V₂]
    {g₁ : Module.End R₁ V₁} {g₂ : Module.End R₂ V₂}
    (e : V₁ ≃ₛₗ[σ] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) :
    g₁.invtSubmodule ≃ g₂.invtSubmodule :=
  (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun W ↦ by
    constructor
    · rintro hW _ ⟨x, hx, rfl⟩
      exact ⟨g₁ x, hW hx, he x⟩
    · intro hW x hx
      obtain ⟨y, hy, hyx⟩ := hW ⟨x, hx, rfl⟩
      have hgy : g₁ x = y := e.injective (by simpa [he x] using hyx.symm)
      simpa [hgy] using hy

/-- The underlying submodule of {lean}`Module.End.invtSubmoduleEquiv e he W` is
{lean}`W.val.map e.toLinearMap`. -/
@[simp]
theorem invtSubmoduleEquiv_apply {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R₁ V₁] [AddCommMonoid V₂] [Module R₂ V₂]
    {g₁ : Module.End R₁ V₁} {g₂ : Module.End R₂ V₂}
    (e : V₁ ≃ₛₗ[σ] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) (W : g₁.invtSubmodule) :
    (invtSubmoduleEquiv e he W).val = W.val.map e.toLinearMap := (rfl)

/-- The underlying submodule of {lean}`(Module.End.invtSubmoduleEquiv e he).symm W` is
{lean}`W.val.comap e.toLinearMap`. -/
@[simp]
theorem invtSubmoduleEquiv_symm_apply {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R₁ V₁] [AddCommMonoid V₂] [Module R₂ V₂]
    {g₁ : Module.End R₁ V₁} {g₂ : Module.End R₂ V₂}
    (e : V₁ ≃ₛₗ[σ] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) (W : g₂.invtSubmodule) :
    ((invtSubmoduleEquiv e he).symm W).val = W.val.comap e.toLinearMap := (rfl)

end Module.End
