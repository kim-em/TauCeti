/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The group structure on the translation orbit space of a submodule

A submodule $`p` of a module $`M` over a ring acts on $`M` by translation, and the orbit space of
this action is the standard carrier {name}`AddAction.orbitRel.Quotient` of $`p` acting on $`M` for
quotients of $`M` by translations, for instance for a complex torus $`E / \Lambda` built from a
lattice $`\Lambda` in a complex vector space $`E`. Two points lie in one orbit exactly when their
difference lies in $`p`, which is also the relation defining the quotient module $`M / p`; so the
orbits are the fibres of any linear map with kernel $`p`.

This file transfers the additive group structure of $`M / p` to the orbit space, so that the orbit
projection is additive, and records the resulting additive equivalence between the two quotients. A
semilinear map carrying $`p` into a submodule $`q` then induces an additive map of orbit spaces,
read through these equivalences from {name}`Submodule.mapQ`, and a semilinear equivalence carrying
$`p` onto $`q` induces an additive equivalence. For lattices $`L \subseteq E` and $`L' \subseteq E'`
in complex vector spaces, these are the group homomorphisms and isomorphisms of complex tori
$`E / L \to E' / L'` underlying the holomorphic maps induced by complex linear maps preserving the
lattices.

For a linear map $`f : M \to M_2` and a submodule $`q` of $`M_2`, the image $`f^{-1}(q) / p` of
$`f^{-1}(q)` in the orbit space contains the image of $`\ker f`, and the quotient of the former by
the latter is $`(q \cap \operatorname{range} f) / (q \cap f(p))`, which is
$`(q \cap \operatorname{range} f) / f(p)` when $`f(p) \subseteq q`. For lattices $`L \subseteq E`,
$`L' \subseteq E'` in complex vector spaces and a complex linear map $`f` with $`f(L) \subseteq L'`,
this is the component group of $`f^{-1}(L') / L`, the kernel of the induced homomorphism of complex
tori $`E / L \to E' / L'`: when $`f(p) \subseteq q`, the subgroup $`f^{-1}(q) / p` is exactly the
kernel of the map of orbit spaces induced by $`f`.

The orbit space of translation by a product {name}`Submodule.prod` of $`p` and $`q` on
$`M \times M_2` is additively equivalent to the product of the orbit spaces of $`p` and $`q`,
compatibly with the maps induced by products of linear maps.

## Main declarations

* {forward}`LinearMap.apply_eq_apply_iff_exists_smul_eq`: the fibres of a linear map with kernel
  $`p` are the orbits of {forward_lean}`Multiplicative p` acting by translations.
* {forward}`Submodule.orbitRelQuotientAddEquiv`: the orbit space of translation by $`p` is
  additively equivalent to the quotient module $`M / p`, by an equivalence sending the orbit of $`x`
  to the class of $`x`.
* {forward}`Submodule.orbitRelQuotient_mk_add`, {forward}`Submodule.orbitRelQuotient_mk_zero`,
  {forward}`Submodule.orbitRelQuotient_mk_neg`, {forward}`Submodule.orbitRelQuotient_mk_sub`: the
  orbit projection is additive.
* {forward}`Submodule.orbitRelQuotient_mk_eq_mk_iff`: two points have the same orbit exactly when
  their difference lies in $`p`.
* {forward}`Submodule.orbitRelQuotient_mk_eq_zero_iff`: its kernel is $`p`.
* {forward}`Submodule.orbitRelQuotientMkHom`: the orbit projection as an additive map.
* {forward}`LinearMap.exact_orbitRelQuotientMkHom_range`: for a linear map $`f`, the sequence
  $`N \to M \to M / \operatorname{range} f` is exact.
* {forward}`Submodule.orbitRelQuotientMap`: the additive map of orbit spaces induced by a semilinear
  map $`f` carrying $`p` into $`q`, functorial in $`f` ({forward}`Submodule.orbitRelQuotientMap_id`,
  {forward}`Submodule.orbitRelQuotientMap_comp`).
* {forward}`Submodule.orbitRelQuotientMap_injective_iff`: the induced map is injective exactly when
  $`f^{-1}(q) \le p`.
* {forward}`Submodule.ker_orbitRelQuotientMap`: the kernel of the induced map is the image
  $`f^{-1}(q) / p` of $`f^{-1}(q)`.
* {forward}`Submodule.orbitRelQuotientCongr`: the additive equivalence of orbit spaces induced by a
  semilinear equivalence $`e` with {name}`Submodule.map` of $`p` along $`e` equal to $`q`.
* {forward}`Submodule.orbitRelQuotientMap_bijective_iff`: for a semilinear equivalence $`e` carrying
  $`p` into $`q`, the induced map is bijective exactly when $`e` carries $`p` onto $`q`.
* {forward}`Submodule.orbitRelQuotientComapQuotientEquiv`: the quotient of $`f^{-1}(q) / p` by the
  image of $`\ker f` is additively equivalent to $`(q \cap \operatorname{range} f) / (q \cap f(p))`.
* {forward}`Submodule.orbitRelQuotientProdAddEquiv`: the orbit space of translation by
  {name}`Submodule.prod` of $`p` and $`q` is additively equivalent to the product of the orbit
  spaces of $`p` and $`q`.
* {forward}`Submodule.orbitRelQuotientProdAddEquiv_orbitRelQuotientMap_prodMap`: through this
  equivalence, the map induced by {name}`LinearMap.prodMap` of $`f` and $`g` is the product of the
  maps induced by $`f` and $`g`.

## References

* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.2.
-/

public section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (p : Submodule R M)

/-- Two points lie in one orbit of translation by a submodule {lean}`p` exactly when their
difference lies in {lean}`p`. -/
theorem Submodule.orbitRel_apply_iff_sub_mem {x y : M} :
    AddAction.orbitRel p M x y ↔ x - y ∈ p :=
  (QuotientAddGroup.rightRel_apply (s := p.toAddSubgroup)).trans <| by
    rw [← sub_eq_add_neg]; exact sub_mem_comm_iff

/-- *The fibres of a linear map with kernel {lean}`p` are the orbits of translations along
{lean}`p`*, for the action of {lean}`p` as the multiplicative group {lean}`Multiplicative p`. -/
theorem LinearMap.apply_eq_apply_iff_exists_smul_eq {N : Type*} [AddCommGroup N] [Module R N]
    {p : Submodule R M} (f : M →ₗ[R] N) (hker : ker f = p) (x y : M) :
    f x = f y ↔ ∃ g : Multiplicative p, g • y = x := by
  rw [← sub_eq_zero, ← map_sub, ← mem_ker, hker]
  refine ⟨fun h ↦ ⟨.ofAdd ⟨x - y, h⟩, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · rw [ofAdd_smul, Submodule.vadd_def, vadd_eq_add, Submodule.coe_mk, sub_add_cancel]
  · rw [← hg, ← ofAdd_toAdd g, ofAdd_smul, Submodule.vadd_def, vadd_eq_add, add_sub_cancel_right]
    exact (Multiplicative.toAdd g).property

/-- The additive group structure on the orbit space of translation by {lean}`p`, transferred from
the quotient module $`M / p`, which is the same quotient of {lean}`M`. -/
instance Submodule.instAddCommGroupOrbitRelQuotient :
    AddCommGroup (AddAction.orbitRel.Quotient p M) :=
  Equiv.addCommGroup (β := M ⧸ p) <|
    Quotient.congrRight fun _ _ ↦ p.orbitRel_apply_iff_sub_mem.trans p.quotientRel_def.symm

/-- The orbit space of translation by {lean}`p` is additively equivalent to the quotient module
$`M / p`, by an equivalence sending the orbit of $`x` to the class of $`x`. -/
def Submodule.orbitRelQuotientAddEquiv : AddAction.orbitRel.Quotient p M ≃+ M ⧸ p :=
  Equiv.addEquiv (β := M ⧸ p) <|
    Quotient.congrRight fun _ _ ↦ p.orbitRel_apply_iff_sub_mem.trans p.quotientRel_def.symm

/-- {name}`Submodule.orbitRelQuotientAddEquiv` sends the orbit of {lean}`x` to the class of
{lean}`x`. -/
@[simp]
theorem Submodule.orbitRelQuotientAddEquiv_mk (x : M) :
    p.orbitRelQuotientAddEquiv (_root_.Quotient.mk (AddAction.orbitRel p M) x) =
      Submodule.Quotient.mk x :=
  (rfl)

/-- The inverse of {name}`Submodule.orbitRelQuotientAddEquiv` sends the class of {lean}`x` to the
orbit of {lean}`x`. -/
@[simp]
theorem Submodule.orbitRelQuotientAddEquiv_symm_mk (x : M) :
    p.orbitRelQuotientAddEquiv.symm (Submodule.Quotient.mk x) =
      _root_.Quotient.mk (AddAction.orbitRel p M) x :=
  (rfl)

/-- The orbit projection for translation by {lean}`p` is additive. -/
@[simp]
theorem Submodule.orbitRelQuotient_mk_add (x y : M) :
    _root_.Quotient.mk (AddAction.orbitRel p M) (x + y) =
      _root_.Quotient.mk (AddAction.orbitRel p M) x +
        _root_.Quotient.mk (AddAction.orbitRel p M) y :=
  p.orbitRelQuotientAddEquiv.injective <| by simp

/-- The orbit projection for translation by {lean}`p` sends $`0` to $`0`. -/
@[simp]
theorem Submodule.orbitRelQuotient_mk_zero :
    _root_.Quotient.mk (AddAction.orbitRel p M) 0 = 0 :=
  p.orbitRelQuotientAddEquiv.injective <| by simp

/-- The orbit projection {lean}`M → AddAction.orbitRel.Quotient p M` for translation by {lean}`p`,
as an additive map. -/
def Submodule.orbitRelQuotientMkHom : M →+ AddAction.orbitRel.Quotient p M where
  toFun := _root_.Quotient.mk (AddAction.orbitRel p M)
  map_zero' := p.orbitRelQuotient_mk_zero
  map_add' := p.orbitRelQuotient_mk_add

/-- As a function, {name}`Submodule.orbitRelQuotientMkHom` is the orbit projection. -/
@[simp]
theorem Submodule.coe_orbitRelQuotientMkHom :
    ⇑p.orbitRelQuotientMkHom = _root_.Quotient.mk (AddAction.orbitRel p M) :=
  (rfl)

/-- The orbit projection for translation by {lean}`p` is surjective. -/
theorem Submodule.orbitRelQuotientMkHom_surjective :
    Function.Surjective p.orbitRelQuotientMkHom :=
  _root_.Quotient.mk_surjective

/-- Two points of {lean}`M` have the same image in the orbit space of translation by {lean}`p`
exactly when their difference lies in {lean}`p`. -/
theorem Submodule.orbitRelQuotient_mk_eq_mk_iff {x y : M} :
    _root_.Quotient.mk (AddAction.orbitRel p M) x = _root_.Quotient.mk (AddAction.orbitRel p M) y ↔
      x - y ∈ p :=
  _root_.Quotient.eq.trans p.orbitRel_apply_iff_sub_mem

/-- A point of {lean}`M` projects to $`0` in the orbit space of translation by {lean}`p` exactly
when it lies in {lean}`p`. -/
@[simp]
theorem Submodule.orbitRelQuotient_mk_eq_zero_iff {x : M} :
    _root_.Quotient.mk (AddAction.orbitRel p M) x = 0 ↔ x ∈ p := by
  rw [← orbitRelQuotient_mk_zero, _root_.Quotient.eq, orbitRel_apply_iff_sub_mem, sub_zero]

/-- The kernel of the orbit projection for translation by {lean}`p` is {lean}`p`. -/
@[simp]
theorem Submodule.ker_orbitRelQuotientMkHom : p.orbitRelQuotientMkHom.ker = p.toAddSubgroup := by
  ext x
  simp

/-- *The period sequence is exact*: for a linear map $`f : N \to M`, the orbit projection for
translation by the range of {lean}`f` is exact after {lean}`f`, in
$`N \to M \to M / \operatorname{range} f`. Read through {name}`Submodule.orbitRelQuotientAddEquiv`,
this is {name}`LinearMap.exact_map_mkQ_range`.
-/
theorem LinearMap.exact_orbitRelQuotientMkHom_range {N : Type*} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) : Function.Exact f (LinearMap.range f).orbitRelQuotientMkHom := fun x ↦ by
  simp

/-- The orbit projection for translation by {lean}`p` commutes with negation. -/
@[simp]
theorem Submodule.orbitRelQuotient_mk_neg (x : M) :
    _root_.Quotient.mk (AddAction.orbitRel p M) (-x) =
      -_root_.Quotient.mk (AddAction.orbitRel p M) x :=
  p.orbitRelQuotientAddEquiv.injective <| by simp

/-- The orbit projection for translation by {lean}`p` commutes with subtraction. -/
@[simp]
theorem Submodule.orbitRelQuotient_mk_sub (x y : M) :
    _root_.Quotient.mk (AddAction.orbitRel p M) (x - y) =
      _root_.Quotient.mk (AddAction.orbitRel p M) x -
        _root_.Quotient.mk (AddAction.orbitRel p M) y :=
  p.orbitRelQuotientAddEquiv.injective <| by simp

section Map

variable {R₂ M₂ : Type*} [Ring R₂] [AddCommGroup M₂] [Module R₂ M₂] (q : Submodule R₂ M₂)
  {τ₁₂ : R →+* R₂}

/-- A semilinear map $`f : M \to M_2` carrying {lean}`p` into {lean}`q` induces an additive map from
the orbit space of translation by {lean}`p` to that of translation by {lean}`q`, sending the orbit
of $`x` to the orbit of $`f(x)`. It is {name}`Submodule.mapQ` read through
{name}`Submodule.orbitRelQuotientAddEquiv`. -/
def Submodule.orbitRelQuotientMap (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ q.comap f) :
    AddAction.orbitRel.Quotient p M →+ AddAction.orbitRel.Quotient q M₂ :=
  q.orbitRelQuotientAddEquiv.symm.toAddMonoidHom.comp <|
    (p.mapQ q f h).toAddMonoidHom.comp p.orbitRelQuotientAddEquiv.toAddMonoidHom

/-- {name}`Submodule.orbitRelQuotientMap` sends the orbit of {lean}`x` to the orbit of {lean}`f x`.
-/
@[simp]
theorem Submodule.orbitRelQuotientMap_mk (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ q.comap f) (x : M) :
    p.orbitRelQuotientMap q f h (_root_.Quotient.mk (AddAction.orbitRel p M) x) =
      _root_.Quotient.mk (AddAction.orbitRel q M₂) (f x) :=
  (rfl)

/-- Read through {name}`Submodule.orbitRelQuotientAddEquiv`, the induced map of orbit spaces is
{name}`Submodule.mapQ`. -/
@[simp]
theorem Submodule.orbitRelQuotientAddEquiv_orbitRelQuotientMap (f : M →ₛₗ[τ₁₂] M₂)
    (h : p ≤ q.comap f) (x : AddAction.orbitRel.Quotient p M) :
    q.orbitRelQuotientAddEquiv (p.orbitRelQuotientMap q f h x) =
      p.mapQ q f h (p.orbitRelQuotientAddEquiv x) :=
  q.orbitRelQuotientAddEquiv.apply_symm_apply _

/-- The identity map induces the identity of the orbit space. -/
@[simp]
theorem Submodule.orbitRelQuotientMap_id
    (h : p ≤ p.comap LinearMap.id := (by rw [Submodule.comap_id])) :
    p.orbitRelQuotientMap p LinearMap.id h = AddMonoidHom.id _ := by
  ext x
  induction x using _root_.Quotient.inductionOn
  simp

/-- The map of orbit spaces induced by a composite is the composite of the induced maps. -/
theorem Submodule.orbitRelQuotientMap_comp {R₃ M₃ : Type*} [Ring R₃] [AddCommGroup M₃]
    [Module R₃ M₃] (r : Submodule R₃ M₃) {τ₂₃ : R₂ →+* R₃} {τ₁₃ : R →+* R₃}
    [RingHomCompTriple τ₁₂ τ₂₃ τ₁₃] (f : M →ₛₗ[τ₁₂] M₂) (g : M₂ →ₛₗ[τ₂₃] M₃)
    (hf : p ≤ q.comap f) (hg : q ≤ r.comap g) (h := hf.trans (Submodule.comap_mono hg)) :
    p.orbitRelQuotientMap r (g.comp f) h =
      (q.orbitRelQuotientMap r g hg).comp (p.orbitRelQuotientMap q f hf) := by
  ext x
  induction x using _root_.Quotient.inductionOn
  simp

/-- The map of orbit spaces induced by {lean}`f` is injective exactly when every point that
{lean}`f` sends into {lean}`q` already lies in {lean}`p`. -/
theorem Submodule.orbitRelQuotientMap_injective_iff (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ q.comap f) :
    Function.Injective (p.orbitRelQuotientMap q f h) ↔ q.comap f ≤ p := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hinj x hx ↦ ?_, fun hle x hx ↦ ?_⟩
  · simpa using hinj (_root_.Quotient.mk _ x) (by simpa using hx)
  · induction x using _root_.Quotient.inductionOn
    simpa using hle (by simpa using hx)

/-- The map of orbit spaces induced by a surjective map is surjective. -/
theorem Submodule.orbitRelQuotientMap_surjective {f : M →ₛₗ[τ₁₂] M₂}
    (hf : Function.Surjective f) (h : p ≤ q.comap f) :
    Function.Surjective (p.orbitRelQuotientMap q f h) := by
  intro y
  induction y using _root_.Quotient.inductionOn with | h y => ?_
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, p.orbitRelQuotientMap_mk q f h x⟩

/-- The kernel of the map of orbit spaces induced by {lean}`f` is the image $`f^{-1}(q) / p` of
$`f^{-1}(q)` in the orbit space of translation by {lean}`p`. For lattices and a complex linear map,
it is the kernel of the induced homomorphism of complex tori. -/
theorem Submodule.ker_orbitRelQuotientMap (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ q.comap f) :
    (p.orbitRelQuotientMap q f h).ker = (q.comap f).toAddSubgroup.map p.orbitRelQuotientMkHom := by
  ext y
  induction y using _root_.Quotient.inductionOn with | h x => ?_
  simp only [AddMonoidHom.mem_ker, orbitRelQuotientMap_mk, orbitRelQuotient_mk_eq_zero_iff,
    AddSubgroup.mem_map, coe_orbitRelQuotientMkHom, _root_.Quotient.eq, orbitRel_apply_iff_sub_mem]
  refine ⟨fun hx ↦ ⟨x, hx, by simp⟩, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
  simpa using q.sub_mem (mem_comap.1 hz) (h hzx)

/-- The range of the map of orbit spaces induced by {lean}`f` is the image of the range of
{lean}`f`. -/
theorem Submodule.range_orbitRelQuotientMap (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ q.comap f) :
    Set.range (p.orbitRelQuotientMap q f h) =
      _root_.Quotient.mk (AddAction.orbitRel q M₂) '' Set.range f := by
  rw [← _root_.Quotient.mk_surjective.range_comp, ← Set.range_comp]
  exact congrArg Set.range (funext <| p.orbitRelQuotientMap_mk q f h)

variable {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]

/-- A semilinear equivalence $`e : M \simeq M_2` carrying {lean}`p` onto {lean}`q` induces an
additive equivalence between the orbit spaces of translation by {lean}`p` and by {lean}`q`, sending
the orbit of $`x` to the orbit of $`e(x)`. It is {name}`Submodule.Quotient.equiv` read through
{name}`Submodule.orbitRelQuotientAddEquiv`. -/
def Submodule.orbitRelQuotientCongr (e : M ≃ₛₗ[σ₁₂] M₂) (he : p.map (e : M →ₛₗ[σ₁₂] M₂) = q) :
    AddAction.orbitRel.Quotient p M ≃+ AddAction.orbitRel.Quotient q M₂ :=
  p.orbitRelQuotientAddEquiv.trans <|
    (Submodule.Quotient.equiv p q e he).toAddEquiv.trans q.orbitRelQuotientAddEquiv.symm

/-- {name}`Submodule.orbitRelQuotientCongr` sends the orbit of {lean}`x` to the orbit of
{lean}`e x`. -/
@[simp]
theorem Submodule.orbitRelQuotientCongr_mk (e : M ≃ₛₗ[σ₁₂] M₂)
    (he : p.map (e : M →ₛₗ[σ₁₂] M₂) = q) (x : M) :
    p.orbitRelQuotientCongr q e he (_root_.Quotient.mk (AddAction.orbitRel p M) x) =
      _root_.Quotient.mk (AddAction.orbitRel q M₂) (e x) :=
  (rfl)

/-- The inverse of the equivalence induced by {lean}`e` is the equivalence induced by
{lean}`e.symm`. -/
@[simp]
theorem Submodule.orbitRelQuotientCongr_symm (e : M ≃ₛₗ[σ₁₂] M₂)
    (he : p.map (e : M →ₛₗ[σ₁₂] M₂) = q) :
    (p.orbitRelQuotientCongr q e he).symm =
      q.orbitRelQuotientCongr p e.symm ((Submodule.map_symm_eq_iff e).2 he) := by
  ext x
  induction x using _root_.Quotient.inductionOn
  simp [AddEquiv.symm_apply_eq]

/-- As an additive map, the equivalence induced by {lean}`e` is the map of orbit spaces induced by
{lean}`e`. -/
@[simp]
theorem Submodule.coe_orbitRelQuotientCongr (e : M ≃ₛₗ[σ₁₂] M₂)
    (he : p.map (e : M →ₛₗ[σ₁₂] M₂) = q) :
    (p.orbitRelQuotientCongr q e he :
        AddAction.orbitRel.Quotient p M →+ AddAction.orbitRel.Quotient q M₂) =
      p.orbitRelQuotientMap q (e : M →ₛₗ[σ₁₂] M₂) (Submodule.map_le_iff_le_comap.1 he.le) := by
  ext x
  induction x using _root_.Quotient.inductionOn
  simp

/-- For a semilinear equivalence {lean}`e` carrying {lean}`p` into {lean}`q`, the induced map of
orbit spaces is bijective exactly when {lean}`e` carries {lean}`p` onto {lean}`q`. -/
theorem Submodule.orbitRelQuotientMap_bijective_iff (e : M ≃ₛₗ[σ₁₂] M₂)
    (h : p ≤ q.comap (e : M →ₛₗ[σ₁₂] M₂)) :
    Function.Bijective (p.orbitRelQuotientMap q (e : M →ₛₗ[σ₁₂] M₂) h) ↔
      p.map (e : M →ₛₗ[σ₁₂] M₂) = q := by
  rw [Function.Bijective, and_iff_left (p.orbitRelQuotientMap_surjective q e.surjective h),
    orbitRelQuotientMap_injective_iff, Submodule.comap_equiv_eq_map_symm,
    Submodule.map_le_iff_le_comap, ← Submodule.map_equiv_eq_comap_symm]
  exact ⟨(Submodule.map_le_iff_le_comap.2 h).antisymm, Eq.ge⟩

end Map

section Preimage

variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (q : Submodule R M₂) (f : M →ₗ[R] M₂)

/-- For a linear map $`f : M \to M_2` and submodules $`p \le M`, $`q \le M_2`, consider the image
$`K` of $`f^{-1}(q)` and the image $`K_0` of $`\ker f` in the orbit space of translation by
{lean}`p`. The quotient $`K / K_0` is additively equivalent to
$`(q \cap \operatorname{range} f) / (q \cap f(p))`, by the map sending the class of the orbit of
$`x \in f^{-1}(q)` to the class of $`f(x)`. Here the denominator $`q \cap f(p)` is the pullback of
$`f(p)` to $`q \cap \operatorname{range} f`; it is $`f(p)` itself when $`f(p) \subseteq q`.

For lattices $`L \subseteq E`, $`L' \subseteq E'` and a complex linear map {lean}`f` with
$`f(L) \subseteq L'`, $`K = f^{-1}(L') / L` is the kernel of the induced homomorphism of complex
tori $`E / L \to E' / L'`, $`K_0` is its identity component, and this is the description of its
component group as $`(L' \cap \operatorname{range} f) / f(L)`. -/
noncomputable def Submodule.orbitRelQuotientComapQuotientEquiv :
    (q.comap f).toAddSubgroup.map p.orbitRelQuotientMkHom ⧸
        ((LinearMap.ker f).toAddSubgroup.map p.orbitRelQuotientMkHom).addSubgroupOf
          ((q.comap f).toAddSubgroup.map p.orbitRelQuotientMkHom) ≃+
      ↥(q ⊓ LinearMap.range f) ⧸ (p.map f).comap (q ⊓ LinearMap.range f).subtype :=
  let K := (q.comap f).toAddSubgroup.map p.orbitRelQuotientMkHom
  let K₀ := ((LinearMap.ker f).toAddSubgroup.map p.orbitRelQuotientMkHom).addSubgroupOf K
  let N := (p.map f).comap (q ⊓ LinearMap.range f).subtype
  -- Both sides are quotients of `f⁻¹(q)`: by `σ`, through the orbit projection, and by `ρ`,
  -- through `f`. The two maps have the same kernel `(ker f + p) ∩ f⁻¹(q)`.
  let ι : q.comap f →+ K :=
    { toFun x := ⟨_root_.Quotient.mk _ x, x, x.property, rfl⟩
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }
  let θ : q.comap f →+ ↥(q ⊓ LinearMap.range f) :=
    { toFun x := ⟨f x, x.property, x, rfl⟩
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }
  let σ := (QuotientAddGroup.mk' K₀).comp ι
  let ρ := N.mkQ.toAddMonoidHom.comp θ
  have hσ : Function.Surjective σ := by
    refine (QuotientAddGroup.mk'_surjective K₀).comp ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hρ : Function.Surjective ρ := by
    refine N.mkQ_surjective.comp ?_
    rintro ⟨_, hy, x, rfl⟩
    exact ⟨⟨x, hy⟩, rfl⟩
  have hker : σ.ker = ρ.ker := by
    ext ⟨x, hx⟩
    suffices (∃ y, f y = 0 ∧ y - x ∈ p) ↔ ∃ z ∈ p, f z = f x by
      simpa [σ, ρ, ι, θ, K₀, N, AddSubgroup.mem_addSubgroupOf, QuotientAddGroup.eq_zero_iff,
        _root_.Quotient.eq, orbitRel_apply_iff_sub_mem] using this
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨x - y, by simpa using p.neg_mem hyx, by simp [hy]⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨x - z, by simp [hzx], by simpa using p.neg_mem hz⟩
  (QuotientAddGroup.quotientKerEquivOfSurjective σ hσ).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans <|
      QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ

/-- {name}`Submodule.orbitRelQuotientComapQuotientEquiv` sends the class of the orbit of
$`x \in f^{-1}(q)` to the class of {lean}`f x`. -/
@[simp]
theorem Submodule.orbitRelQuotientComapQuotientEquiv_mk {x : M} (hx : x ∈ q.comap f) :
    p.orbitRelQuotientComapQuotientEquiv q f
        (QuotientAddGroup.mk ⟨_root_.Quotient.mk (AddAction.orbitRel p M) x, x, hx,
          congrFun p.coe_orbitRelQuotientMkHom x⟩) =
      Submodule.Quotient.mk ⟨f x, hx, x, rfl⟩ := by
  -- By construction the first factor of the equivalence inverts the map sending `⟨x, hx⟩` to
  -- the class of the orbit of `x`, and the last factor sends `⟨x, hx⟩` to the class of `f x`.
  rw [orbitRelQuotientComapQuotientEquiv, AddEquiv.trans_apply]
  exact congrArg _ (AddEquiv.symm_apply_apply _ (QuotientAddGroup.mk (⟨x, hx⟩ : q.comap f)))

end Preimage

section Prod

variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (q : Submodule R M₂)

/-- The orbit relation of translation by {lean}`p.prod q` on $`M \times M_2` is the product of the
orbit relations of translation by {lean}`p` on {lean}`M` and by {lean}`q` on {lean}`M₂`. -/
theorem Submodule.orbitRel_prod :
    AddAction.orbitRel (p.prod q) (M × M₂) =
      (AddAction.orbitRel p M).prod (AddAction.orbitRel q M₂) :=
  Setoid.ext fun x y ↦ by
    rw [orbitRel_apply_iff_sub_mem, Setoid.prod_apply, orbitRel_apply_iff_sub_mem,
      orbitRel_apply_iff_sub_mem]
    exact Submodule.mem_prod

/-- The orbit space of translation by {lean}`p.prod q` on $`M \times M_2` is additively equivalent
to the product of the orbit spaces of translation by {lean}`p` on {lean}`M` and by {lean}`q` on
{lean}`M₂`, by the equivalence sending the orbit of $`(x, y)` to the pair of orbits of $`x` and
$`y`. For lattices $`L \subseteq E` and $`L' \subseteq E'` in complex vector spaces, this identifies
the complex torus $`(E \times E') / (L \times L')` with the product of the complex tori $`E / L` and
$`E' / L'`. -/
def Submodule.orbitRelQuotientProdAddEquiv :
    AddAction.orbitRel.Quotient (p.prod q) (M × M₂) ≃+
      AddAction.orbitRel.Quotient p M × AddAction.orbitRel.Quotient q M₂ where
  toEquiv := (Quotient.congrRight fun x y ↦ by rw [p.orbitRel_prod q]).trans
    (Setoid.prodQuotientEquiv _ _).symm
  map_add' x y := by
    induction x, y using _root_.Quotient.inductionOn₂ with | h x y => ?_
    rw [← (p.prod q).orbitRelQuotient_mk_add]
    exact Prod.ext (p.orbitRelQuotient_mk_add _ _) (q.orbitRelQuotient_mk_add _ _)

/-- {name}`Submodule.orbitRelQuotientProdAddEquiv` sends the orbit of {lean}`x` to the pair of
orbits of its components. -/
@[simp]
theorem Submodule.orbitRelQuotientProdAddEquiv_mk (x : M × M₂) :
    p.orbitRelQuotientProdAddEquiv q (_root_.Quotient.mk (AddAction.orbitRel (p.prod q) _) x) =
      (_root_.Quotient.mk (AddAction.orbitRel p M) x.1,
        _root_.Quotient.mk (AddAction.orbitRel q M₂) x.2) :=
  (rfl)

/-- The inverse of {name}`Submodule.orbitRelQuotientProdAddEquiv` sends a pair of orbits of
{lean}`x` and {lean}`y` to the orbit of $`(x, y)`. -/
@[simp]
theorem Submodule.orbitRelQuotientProdAddEquiv_symm_mk (x : M) (y : M₂) :
    (p.orbitRelQuotientProdAddEquiv q).symm
        (_root_.Quotient.mk (AddAction.orbitRel p M) x,
          _root_.Quotient.mk (AddAction.orbitRel q M₂) y) =
      _root_.Quotient.mk (AddAction.orbitRel (p.prod q) (M × M₂)) (x, y) :=
  (rfl)

/-- The map of orbit spaces induced by a product {lean}`f.prodMap g` is, through
{name}`Submodule.orbitRelQuotientProdAddEquiv`, the product of the maps induced by {lean}`f` and by
{lean}`g`. For lattices and complex linear maps, the homomorphism of complex tori induced by
$`f \times g` is the product of the homomorphisms induced by {lean}`f` and {lean}`g`. -/
@[simp]
theorem Submodule.orbitRelQuotientProdAddEquiv_orbitRelQuotientMap_prodMap {N N₂ : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup N₂] [Module R N₂] (r : Submodule R N)
    (r₂ : Submodule R N₂) (f : M →ₗ[R] N) (g : M₂ →ₗ[R] N₂) (hf : p ≤ r.comap f)
    (hg : q ≤ r₂.comap g)
    (h : p.prod q ≤ (r.prod r₂).comap (f.prodMap g) :=
      (LinearMap.prodMap_comap_prod f g r r₂).symm ▸ Submodule.prod_mono hf hg)
    (x : AddAction.orbitRel.Quotient (p.prod q) (M × M₂)) :
    r.orbitRelQuotientProdAddEquiv r₂
        ((p.prod q).orbitRelQuotientMap (r.prod r₂) (f.prodMap g) h x) =
      Prod.map (p.orbitRelQuotientMap r f hf) (q.orbitRelQuotientMap r₂ g hg)
        (p.orbitRelQuotientProdAddEquiv q x) := by
  induction x using _root_.Quotient.inductionOn
  simp

end Prod
