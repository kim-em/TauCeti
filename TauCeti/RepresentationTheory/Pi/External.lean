/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Equiv.Pi
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# External products of families of representations

For representations $`\rho i` of monoids $`G(i)` on modules $`V(i)`, the *external product*
{name}`Representation.externalPi` of $`\rho` is the representation of the product group
$`\prod_{i} G(i)` on $`\prod_{i} V(i)` in which $`g` acts on the $`i`-th coordinate by
$`\rho(i)(g(i))`. Restricted along the diagonal of a single group it is the product
{name}`Representation.pi` of representations of that group
({forward}`Representation.externalPi_comp_diag`), and a single factor $`G(i)` acts on the
$`i`-th coordinate alone ({forward}`Representation.externalPi_mulSingle`). On finite products of
finite free modules the determinant of the action of $`g` is the product of the determinants of its
components ({forward}`Representation.det_externalPi`).

For a finite set $`I` of indices this is the representation of
$`\Gamma_I = \prod_{\alpha \in I} \Gamma_{\alpha}` on $`E_I = \bigoplus_{\alpha \in I} E_{\alpha}`
that carries the obstruction spaces of an implicit atlas, in the sense of Pardon. The file provides
the maps between these representations that the atlas axioms use:

* the coordinate projections $`E_I \to E_{\alpha}`, equivariant for $`\Gamma_I` acting on
  $`E_{\alpha}` through $`\Gamma_{\alpha}`;
* for finite sets $`s \subseteq t`, the restriction $`E_t \to E_s` and the extension by zero
  $`E_s \to E_t`, equivariant for $`\Gamma_t` acting on $`E_s` through the restriction
  $`\Gamma_t \to \Gamma_s`; restriction after extension is the identity, and both are compatible
  with composition;
* for disjoint $`s` and $`t`, the identification of $`E_{s \cup t}` with $`E_s \times E_t`,
  equivariant for $`\Gamma_s \times \Gamma_t \simeq \Gamma_{s \cup t}`; under it the projections are
  the restrictions and the inclusions of the factors are the extensions by zero;
* for an equivalence $`e : \iota' \simeq \iota` of index types, the identification of the external
  product of $`\rho` with that of the relabelled family $`\rho \circ e`, compatible with composition
  of equivalences.

The disjoint-union identification is associative on underlying functions
({name}`Equiv.restrict₂_piFinsetUnion_assoc`).

## Main definitions

* {forward}`Representation.externalPi`: the external product of a family of representations.
* {forward}`Representation.externalPiProj`: the equivariant coordinate projection.
* {forward}`Representation.externalPiRestrict₂`: the equivariant restriction to a smaller finite
  set.
* {forward}`Representation.externalPiExtend`: the equivariant extension by zero to a larger finite
  set.
* {forward}`Representation.externalPiUnion`: the equivariant splitting over a disjoint union.
* {forward}`Representation.externalPiCongrLeft`: the equivariant relabelling of the index type.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Definition 3.1.1.
-/

public section

namespace Representation

variable {k ι : Type*} [CommSemiring k] {G : ι → Type*} [∀ i, Monoid (G i)] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k (G i) (V i))

/-- *The external product* of a family of representations $`\rho i` of $`G(i)` on $`V(i)`: the
representation of {lean}`∀ i, G i` on {lean}`∀ i, V i` in which $`g` acts on the $`i`-th coordinate
by $`\rho(i)(g(i))`. -/
noncomputable def externalPi : Representation k (∀ i, G i) (∀ i, V i) :=
  pi fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)

/-- {lean}`g` acts on the {lean}`i`-th coordinate by {lean}`ρ i (g i)`. -/
@[simp]
theorem externalPi_apply (g : ∀ i, G i) (x : ∀ i, V i) (i : ι) :
    externalPi ρ g x i = ρ i (g i) (x i) := by
  simp [externalPi]

/-- *The product of representations of one group is the diagonal restriction of the external
product.* -/
@[simp]
theorem externalPi_comp_diag {H : Type*} [Monoid H] (σ : ∀ i, Representation k H (V i)) :
    (externalPi σ).comp (MonoidHom.pi fun _ ↦ MonoidHom.id H) = pi σ := by
  ext
  simp

/-- An element of the single factor {lean}`G i` acts on the {lean}`i`-th coordinate alone. -/
theorem externalPi_mulSingle [DecidableEq ι] (i : ι) (g : G i) (x : ∀ i, V i) :
    externalPi ρ (Pi.mulSingle i g) x = Function.update x i (ρ i g (x i)) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- {lean}`g` acts by the coordinatewise endomorphism with components $`\rho(i)(g(i))`. -/
theorem externalPi_eq_piMap (g : ∀ i, G i) :
    externalPi ρ g = LinearMap.piMap fun i ↦ ρ i (g i) := by
  ext
  simp

/-- The determinant of the action of {lean}`g` on a finite product of finite free modules is the
product of the determinants of its components. -/
theorem det_externalPi {k : Type*} [CommRing k] [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Free k (V i)]
    [∀ i, Module.Finite k (V i)] (ρ : ∀ i, Representation k (G i) (V i)) (g : ∀ i, G i) :
    LinearMap.det (externalPi ρ g) = ∏ i, LinearMap.det (ρ i (g i)) := by
  rw [externalPi_eq_piMap, LinearMap.det_piMap]

/-- *The coordinate projection* {lean}`(∀ i, V i) → V i`, equivariant for {lean}`∀ i, G i` acting on
{lean}`V i` through its factor {lean}`G i`. -/
noncomputable def externalPiProj (i : ι) :
    IntertwiningMap (externalPi ρ) ((ρ i).comp (Pi.evalMonoidHom G i)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun _ _ ↦ by simp

/-- {lean}`externalPiProj ρ i` takes the {lean}`i`-th coordinate. -/
@[simp]
theorem externalPiProj_apply (i : ι) (x : ∀ i, V i) : externalPiProj ρ i x = x i :=
  (rfl)

/-! ### Products indexed by finite sets -/

section Finset

variable {s t u : Finset ι}

/-- *The restriction* from the coordinates in {lean}`t` to those in $`s \subseteq t`, equivariant
for the product over {lean}`t` acting on the product over {lean}`s` through the restriction of
groups. -/
noncomputable def externalPiRestrict₂ (h : s ⊆ t) :
    IntertwiningMap (externalPi fun i : t ↦ ρ i)
      ((externalPi fun i : s ↦ ρ i).comp (Finset.restrict₂MonoidHom G h)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.pi fun i : s ↦ LinearMap.proj (⟨i, h i.property⟩ : t)) fun _ _ ↦ funext fun _ ↦ by
        simp

/-- {lean}`externalPiRestrict₂ ρ h` restricts a family to the smaller finite set. -/
@[simp]
theorem externalPiRestrict₂_apply (h : s ⊆ t) (x : ∀ i : t, V i) :
    externalPiRestrict₂ ρ h x = Finset.restrict₂ h x :=
  (rfl)

variable [DecidableEq ι]

/-- *The extension by zero* from the coordinates in {lean}`s` to those in $`t \supseteq s`,
equivariant for the product over {lean}`t` acting on the product over {lean}`s` through the
restriction of groups. -/
noncomputable def externalPiExtend (h : s ⊆ t) :
    IntertwiningMap ((externalPi fun i : s ↦ ρ i).comp (Finset.restrict₂MonoidHom G h))
      (externalPi fun i : t ↦ ρ i) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.pi fun j : t ↦ if hj : (j : ι) ∈ s then LinearMap.proj (⟨j, hj⟩ : s) else 0)
    fun g x ↦ funext fun j ↦ by
      by_cases hj : (j : ι) ∈ s <;> simp [hj]

/-- The extension by zero takes the value of {lean}`x` at the indices of {lean}`s` and vanishes
elsewhere. -/
theorem externalPiExtend_apply (h : s ⊆ t) (x : ∀ i : s, V i) (j : t) :
    externalPiExtend ρ h x j = if hj : (j : ι) ∈ s then x ⟨j, hj⟩ else 0 := by
  by_cases hj : (j : ι) ∈ s <;> simp [externalPiExtend, hj]

/-- The extension by zero takes the value of {lean}`x` at an index of {lean}`s`. -/
@[simp]
theorem externalPiExtend_apply_of_mem (h : s ⊆ t) (x : ∀ i : s, V i) {j : t}
    (hj : (j : ι) ∈ s) : externalPiExtend ρ h x j = x ⟨j, hj⟩ := by
  simp [externalPiExtend_apply, hj]

/-- The extension by zero vanishes at an index outside {lean}`s`. -/
@[simp]
theorem externalPiExtend_apply_of_notMem (h : s ⊆ t) (x : ∀ i : s, V i) {j : t}
    (hj : (j : ι) ∉ s) : externalPiExtend ρ h x j = 0 := by
  simp [externalPiExtend_apply, hj]

/-- *Restriction after extension by zero is the identity.* -/
@[simp]
theorem restrict₂_externalPiExtend (h : s ⊆ t) (x : ∀ i : s, V i) :
    Finset.restrict₂ h (externalPiExtend ρ h x) = x :=
  funext fun i ↦ by simp

/-- Extending by zero from {lean}`s` to {lean}`t` and then to {lean}`u` is extending by zero from
{lean}`s` to {lean}`u`. -/
@[simp]
theorem externalPiExtend_externalPiExtend (hst : s ⊆ t) (htu : t ⊆ u) (x : ∀ i : s, V i) :
    externalPiExtend ρ htu (externalPiExtend ρ hst x) = externalPiExtend ρ (hst.trans htu) x := by
  funext j
  by_cases hs : (j : ι) ∈ s
  · simp [hs, hst hs]
  · by_cases ht : (j : ι) ∈ t <;> simp [hs, ht]

/-- *The splitting over a disjoint union.* For disjoint {lean}`s` and {lean}`t`, the restrictions to
{lean}`s` and to {lean}`t` identify the product over $`s \cup t` with the product of the products
over {lean}`s` and over {lean}`t`, equivariantly for
{lean}`(∀ i : s, G i) × (∀ i : t, G i) ≃* ∀ i : (s ∪ t : Finset ι), G i`. -/
noncomputable def externalPiUnion (h : Disjoint s t) :
    Equiv ((externalPi fun i : (s ∪ t : Finset ι) ↦ ρ i).comp
        (MulEquiv.piFinsetUnion G h).toMonoidHom)
      (Representation.prod ((externalPi fun i : s ↦ ρ i).comp (MonoidHom.fst _ _))
        ((externalPi fun i : t ↦ ρ i).comp (MonoidHom.snd _ _))) :=
  .mk (LinearEquiv.piFinsetUnion k V h).symm fun g ↦ LinearMap.ext fun x ↦ by
    ext i
    · simp [Equiv.piFinsetUnion_left G h i.property]
    · simp [Equiv.piFinsetUnion_right G h i.property]

/-- The splitting over a disjoint union takes the restrictions to the two pieces. -/
@[simp]
theorem externalPiUnion_apply (h : Disjoint s t) (x : ∀ i : (s ∪ t : Finset ι), V i) :
    externalPiUnion ρ h x =
      (Finset.restrict₂ Finset.subset_union_left x,
        Finset.restrict₂ Finset.subset_union_right x) := by
  rw [externalPiUnion, Equiv.mk_apply]
  simp

/-- The inverse of the splitting over a disjoint union glues the two families. -/
@[simp]
theorem externalPiUnion_symm_apply (h : Disjoint s t) (x : (∀ i : s, V i) × ∀ i : t, V i) :
    (externalPiUnion ρ h).symm x = Equiv.piFinsetUnion V h x := by
  rw [externalPiUnion, Equiv.mk_symm, Equiv.mk_apply]
  simp

/-- Under the splitting over a disjoint union, the inclusion of the first factor is the extension
by zero from {lean}`s`. -/
theorem externalPiUnion_symm_inl (h : Disjoint s t) (x : ∀ i : s, V i) :
    (externalPiUnion ρ h).symm (x, 0) = externalPiExtend ρ Finset.subset_union_left x := by
  rw [externalPiUnion_symm_apply]
  funext ⟨i, hi⟩
  by_cases hs : i ∈ s
  · simp [Equiv.piFinsetUnion_left V h hs, hs]
  · simp [Equiv.piFinsetUnion_right V h ((Finset.mem_union.1 hi).resolve_left hs), hs]

/-- Under the splitting over a disjoint union, the inclusion of the second factor is the extension
by zero from {lean}`t`. -/
theorem externalPiUnion_symm_inr (h : Disjoint s t) (y : ∀ i : t, V i) :
    (externalPiUnion ρ h).symm (0, y) = externalPiExtend ρ Finset.subset_union_right y := by
  rw [externalPiUnion_symm_apply]
  funext ⟨i, hi⟩
  by_cases ht : i ∈ t
  · simp [Equiv.piFinsetUnion_right V h ht, ht]
  · simp [Equiv.piFinsetUnion_left V h ((Finset.mem_union.1 hi).resolve_right ht), ht]

end Finset

/-! ### Relabelling the index type -/

section CongrLeft

variable {ι' ι'' : Type*}

/-- *Relabelling the index type* along $`e : \iota' \simeq \iota`: reading the coordinates through
{lean}`e` identifies the external product of {lean}`ρ` with that of the relabelled family
{lean}`fun i' ↦ ρ (e i')`, equivariantly for the relabelling {lean}`(∀ i', G (e i')) ≃* ∀ i, G i` of
the groups. -/
noncomputable def externalPiCongrLeft (e : ι' ≃ ι) :
    Equiv ((externalPi ρ).comp (MulEquiv.piCongrLeft G e).toMonoidHom)
      (externalPi fun i' ↦ ρ (e i')) :=
  .mk (LinearEquiv.piCongrLeft k V e).symm fun g ↦ LinearMap.ext fun x ↦ funext fun i' ↦ by
    simp

/-- {lean}`externalPiCongrLeft ρ e` reads the coordinate at {lean}`i'` from {lean}`e i'`. -/
@[simp]
theorem externalPiCongrLeft_apply (e : ι' ≃ ι) (x : ∀ i, V i) (i' : ι') :
    externalPiCongrLeft ρ e x i' = x (e i') := by
  rw [externalPiCongrLeft, Equiv.mk_apply, LinearEquiv.piCongrLeft_symm_apply]

/-- The inverse of {lean}`externalPiCongrLeft ρ e` relabels the coordinates along {lean}`e`. -/
@[simp]
theorem externalPiCongrLeft_symm_apply (e : ι' ≃ ι) (x : ∀ i', V (e i')) :
    (externalPiCongrLeft ρ e).symm x = LinearEquiv.piCongrLeft k V e x := by
  rw [externalPiCongrLeft, Equiv.mk_symm, Equiv.mk_apply, LinearEquiv.symm_symm]

/-- *Relabelling is compatible with composition*: relabelling along {lean}`e₂` and then along
{lean}`e₁` is relabelling along {lean}`e₁.trans e₂`, on the underlying linear equivalences. -/
theorem externalPiCongrLeft_trans (e₁ : ι'' ≃ ι') (e₂ : ι' ≃ ι) :
    (externalPiCongrLeft ρ e₂).toLinearEquiv.trans
        (externalPiCongrLeft (fun i' ↦ ρ (e₂ i')) e₁).toLinearEquiv =
      (externalPiCongrLeft ρ (e₁.trans e₂)).toLinearEquiv := by
  simp only [externalPiCongrLeft, Equiv.toLinearEquiv_mk']
  rw [← LinearEquiv.trans_symm]
  exact congr_arg LinearEquiv.symm (LinearEquiv.piCongrLeft_trans k V e₁ e₂)

end CongrLeft

end Representation
