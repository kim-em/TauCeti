/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.End
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Complement.Conjugacy
import TauCeti.GroupTheory.Complement.Supplement
import TauCeti.GroupTheory.SemidirectProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points of coprime actions

Let a group $`S` act by automorphisms on a group $`X` through a monoid homomorphism $`\varphi` from
$`S` to $`\operatorname{MulAut}(X)`, with {forward_lean}`Nat.card S` and {forward_lean}`Nat.card X`
coprime (so both groups are finite unless one of them is trivial) and $`S` or $`X` solvable, and let
$`X \rtimes[\varphi] S` act on a set $`\Omega`. *Glauberman's lemma* says that if the $`X`-orbit of
a point is $`S`-invariant, it contains an $`S`-fixed point, and that the $`S`-fixed points of an
$`X`-orbit form a single orbit of the fixed-point subgroup $`C_X(S)`. Writing the actions of $`X`
and $`S` through {name}`SemidirectProduct.inl` and {name}`SemidirectProduct.inr` encodes the
compatibility $`s \cdot (x \cdot \omega) = (\varphi s x) \cdot (s \cdot \omega)` of the two actions.

The proof works in $`G = X \rtimes S`, where $`X` is a normal subgroup of order coprime to its index
with complement $`S`. If the $`X`-orbit of $`\omega` is $`S`-invariant, the stabilizer of $`\omega`
supplements $`X`, so it contains a complement of $`X`, which is conjugate to $`S` by the conjugacy
of coprime complements. If $`S` fixes $`\omega` and $`x \cdot \omega`, then $`S` and its conjugate
by $`x^{-1}` are complements of $`X` inside the stabilizer of $`\omega`, hence conjugate by an
element $`y` of $`X` fixing $`\omega`; then $`x y` normalizes $`S`, which for an element of $`X`
means that it is fixed by $`S`.

Applied to $`\Gamma \rtimes S` acting on $`\Gamma`, with $`\Gamma` acting by conjugation, this
compares the conjugacy classes of $`\Gamma` with those of $`C = C_{\Gamma}(S)`: two elements of $`C`
conjugate in $`\Gamma` are conjugate in $`C`, and every $`S`-invariant class of $`\Gamma` meets
$`C`, so that $`t \mapsto` (the class of $`t` in $`\Gamma`) is a bijection from the classes of $`C`
onto the $`S`-invariant classes of $`\Gamma`. Applied to $`H \rtimes S` acting on $`\Gamma`, for an
$`S`-invariant subgroup $`H`, with $`H` acting by right multiplication with the inverse, it shows
that an $`S`-invariant left coset $`g H`, the $`H`-orbit of $`g`, meets $`C`; this needs only $`|H|`
coprime to $`|S|` and $`S` or $`H` solvable. Passing to the largest $`S`-invariant subgroup of $`H`,
so does every coset $`g H` of any subgroup $`H` with $`s \cdot g \in g H` for all $`s`. These counts
are what compare the $`S`-invariant characters of $`\Gamma` with the characters of $`C`.

## Main results

* {forward}`TauCeti.exists_forall_inr_smul_inl_smul_eq_of_coprime`: an $`S`-invariant $`X`-orbit
  contains an $`S`-fixed point.
* {forward}`TauCeti.exists_forall_apply_eq_and_inl_smul_eq_of_coprime`: the $`S`-fixed points of an
  $`X`-orbit form one orbit of $`C_X(S)`.
* {forward}`TauCeti.isConj_coe_fixedPoints_subgroup_iff_of_coprime`: two elements of
  $`C_{\Gamma}(S)` conjugate in $`\Gamma` are conjugate in $`C_{\Gamma}(S)`.
* {forward}`TauCeti.exists_mem_fixedPoints_subgroup_isConj_of_coprime`: an $`S`-invariant conjugacy
  class of $`\Gamma` meets $`C_{\Gamma}(S)`.
* {forward}`TauCeti.exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime`: a left coset $`g H` of
  a subgroup of order coprime to $`|S|` with $`s \cdot g \in g H` for all $`s` (for $`S`-invariant
  $`H`, an $`S`-invariant coset) meets $`C_{\Gamma}(S)`.
* {forward}`TauCeti.bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime` and
  {forward}`TauCeti.natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime`:
  the conjugacy classes of $`C_{\Gamma}(S)` correspond to the $`S`-invariant conjugacy classes of
  $`\Gamma`.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_, Canad. J.
  Math. *20* (1968), 1465–1488, Lemma 3.
* I. M. Isaacs, _Character Theory of Finite Groups_ (1976), Chapter 13, Glauberman's lemma.
* I. M. Isaacs, _Finite Group Theory_, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, Chapter 3.
-/

public section

open scoped Pointwise

open SemidirectProduct MulAction

namespace TauCeti

section Glauberman

variable {S X Ω : Type*} [Group S] [Group X] {φ : S →* MulAut X} [MulAction (X ⋊[φ] S) Ω]

/-- *Glauberman's lemma, existence of fixed points.* Let a group {lean}`S` act on a group {lean}`X`
of coprime order, with {lean}`S` or {lean}`X` solvable, and let $`X \rtimes S` act on {lean}`Ω`. If
the {lean}`X`-orbit of {lean}`ω` is {lean}`S`-invariant, it contains a point fixed by {lean}`S`. -/
theorem exists_forall_inr_smul_inl_smul_eq_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card X))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable X) {ω : Ω}
    (hω : ∀ s : S, ∃ x : X, (inr s : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω) :
    ∃ x : X, ∀ s : S,
      (inr s : X ⋊[φ] S) • (inl x : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω := by
  have hcop' := coprime_card_index_ker_rightHom (φ := φ) hcop
  -- The stabilizer of `ω` supplements the image of `X`.
  have hsup : (rightHom : X ⋊[φ] S →* S).ker ⊔ stabilizer _ ω = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨x, hx⟩ := hω g.right
    have hg : g = inl (g.left * x) * ((inl x)⁻¹ * inr g.right) := by
      rw [map_mul, mul_assoc, mul_inv_cancel_left, inl_left_mul_inr_right]
    rw [hg]
    refine Subgroup.mul_mem_sup (by simp) ?_
    rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
  obtain ⟨K, hKM, hK⟩ := Subgroup.exists_isComplement'_le_of_sup_eq_top hcop' hsup
  -- That complement is a conjugate of the image of `S` by an element of the image of `X`.
  obtain ⟨n, ⟨hn, -⟩, rfl⟩ := isComplement'_ker_rightHom_range_inr.exists_mem_inf_conj_smul_eq_of_le
    (hsolv.symm.imp (fun (_ : Group.IsSolvable X) => inferInstance)
      fun (_ : Group.IsSolvable S) => inferInstance)
    hcop' hK le_top le_top
  rw [← range_inl_eq_ker_rightHom] at hn
  obtain ⟨z, rfl⟩ := hn
  refine ⟨z⁻¹, fun s => ?_⟩
  have hfix : (inl z * inr s * (inl z)⁻¹) • ω = ω := hKM <| by
    rw [mem_conj_smul]
    simp [mul_assoc]
  simpa [mul_smul] using congrArg ((inl z : X ⋊[φ] S)⁻¹ • ·) hfix

/-- *Glauberman's lemma, fixed points form one orbit.* Let a group {lean}`S` act on a group
{lean}`X` of coprime order, with {lean}`S` or {lean}`X` solvable, and let $`X \rtimes S` act on
{lean}`Ω`. If {lean}`S` fixes {lean}`ω` and $`x \cdot \omega`, then
$`x \cdot \omega = c \cdot \omega` for some $`c \in X` fixed by {lean}`S`. -/
theorem exists_forall_apply_eq_and_inl_smul_eq_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card X))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable X) {ω : Ω}
    (hω : ∀ s : S, (inr s : X ⋊[φ] S) • ω = ω) {x : X}
    (hx : ∀ s : S,
      (inr s : X ⋊[φ] S) • (inl x : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω) :
    ∃ c : X, (∀ s : S, φ s c = c) ∧ (inl c : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω := by
  have hQ := isComplement'_ker_rightHom_range_inr (φ := φ)
  -- The image of `S` and its conjugate by `(inl x)⁻¹` are complements inside the stabilizer.
  have hQM : (inr : S →* X ⋊[φ] S).range ≤ stabilizer _ ω := by
    rintro _ ⟨s, rfl⟩
    exact hω s
  have hQ'M : MulAut.conj (inl x : X ⋊[φ] S)⁻¹ • (inr : S →* X ⋊[φ] S).range ≤
      stabilizer _ ω := by
    intro g hg
    rw [mem_conj_smul, inv_inv] at hg
    obtain ⟨s, hs⟩ := hg
    have hg : g = (inl x)⁻¹ * inr s * inl x := by
      rw [hs]
      group
    rw [mem_stabilizer_iff, hg, mul_smul, mul_smul, hx s, inv_smul_smul]
  obtain ⟨n, ⟨hn, hnM⟩, hconj⟩ := hQ.exists_mem_inf_conj_smul_eq_of_le
    (hsolv.symm.imp (fun (_ : Group.IsSolvable X) => inferInstance)
      fun (_ : Group.IsSolvable S) => inferInstance)
    (coprime_card_index_ker_rightHom hcop) (hQ.conj_smul _) hQM hQ'M
  rw [← range_inl_eq_ker_rightHom] at hn
  obtain ⟨y, rfl⟩ := hn
  -- Then `inl (x * y)` normalizes the image of `S`.
  have hnorm : MulAut.conj (inl (x * y) : X ⋊[φ] S) • (inr : S →* X ⋊[φ] S).range =
      (inr : S →* X ⋊[φ] S).range := by
    rw [map_mul, map_mul, mul_smul, hconj]
    simp
  refine ⟨x * y, conj_smul_range_inr_eq_iff.1 hnorm, ?_⟩
  rw [map_mul, mul_smul, hnM]

end Glauberman

section FixedPointSubgroup

variable {S Γ : Type*} [Group S] [Group Γ] [MulDistribMulAction S Γ]

section Conjugation

/-- $`\Gamma \rtimes S` acts on {lean}`Γ` by automorphisms, {lean}`Γ` by conjugation and {lean}`S`
through its action. -/
private def conjMulAut : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* MulAut Γ :=
  lift MulAut.conj (MulDistribMulAction.toMulAut S Γ) fun s => by
    ext x y
    simp [smul_mul', smul_inv']

/-- The action of $`\Gamma \rtimes S` on {lean}`Γ` through {name}`conjMulAut`. -/
private abbrev conjAction : MulAction (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) Γ :=
  MulAction.compHom Γ conjMulAut

attribute [local instance] conjAction

private theorem inl_smul_eq_conj (x y : Γ) :
    (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = x * y * x⁻¹ := by
  simp [MulAction.compHom_smul_def, conjMulAut]

private theorem inr_smul_eq_smul (s : S) (y : Γ) :
    (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = s • y := by
  simp [MulAction.compHom_smul_def, conjMulAut]

private theorem inr_smul_coe_fixedPoints (t : FixedPoints.subgroup S Γ) (s : S) :
    (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • (t : Γ) = t := by
  rw [inr_smul_eq_smul]
  exact (FixedPoints.mem_subgroup S Γ _).1 t.property s

/-- *Elements of $`C_{\Gamma}(S)` conjugate in {lean}`Γ` are conjugate in $`C_{\Gamma}(S)`*, for an
action of {lean}`S` on {lean}`Γ` of coprime order with {lean}`S` or {lean}`Γ` solvable. -/
theorem isConj_coe_fixedPoints_subgroup_iff_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) {t t' : FixedPoints.subgroup S Γ} :
    IsConj (t : Γ) t' ↔ IsConj t t' := by
  refine ⟨fun h => ?_, (FixedPoints.subgroup S Γ).subtype.map_isConj⟩
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  obtain ⟨c, hc, hct⟩ := exists_forall_apply_eq_and_inl_smul_eq_of_coprime hcop hsolv
    (inr_smul_coe_fixedPoints t) (x := x)
    (fun s => by rw [inl_smul_eq_conj, hx, inr_smul_coe_fixedPoints])
  refine isConj_iff.2 ⟨⟨c, (FixedPoints.mem_subgroup S Γ c).2 hc⟩, Subtype.ext ?_⟩
  rw [inl_smul_eq_conj, inl_smul_eq_conj, hx] at hct
  simpa using hct

/-- *An {lean}`S`-invariant conjugacy class of {lean}`Γ` meets $`C_{\Gamma}(S)`*, for an action of
{lean}`S` on {lean}`Γ` of coprime order with {lean}`S` or {lean}`Γ` solvable: if $`s \cdot g` is
conjugate to {lean}`g` for every $`s`, then {lean}`g` is conjugate to an element fixed by {lean}`S`.
-/
theorem exists_mem_fixedPoints_subgroup_isConj_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) {g : Γ} (hg : ∀ s : S, IsConj (s • g) g) :
    ∃ t ∈ FixedPoints.subgroup S Γ, IsConj t g := by
  obtain ⟨x, hx⟩ := exists_forall_inr_smul_inl_smul_eq_of_coprime hcop hsolv (ω := g) fun s => by
    obtain ⟨c, hc⟩ := isConj_iff.1 (hg s).symm
    exact ⟨c, by rw [inr_smul_eq_smul, inl_smul_eq_conj, hc]⟩
  refine ⟨x * g * x⁻¹, (FixedPoints.mem_subgroup S Γ _).2 fun s => ?_,
    (isConj_iff.2 ⟨x, rfl⟩).symm⟩
  rw [← inl_smul_eq_conj (S := S), ← inr_smul_eq_smul (Γ := Γ)]
  exact hx s

/-- *The conjugacy classes of $`C_{\Gamma}(S)` are the {lean}`S`-invariant conjugacy classes of
{lean}`Γ`*: for an action of {lean}`S` on {lean}`Γ` of coprime order with {lean}`S` or {lean}`Γ`
solvable, sending a class of $`C_{\Gamma}(S)` to the class of {lean}`Γ` containing it is a bijection
onto the classes fixed by {lean}`S`. -/
theorem bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) :
    Set.BijOn (ConjClasses.map (FixedPoints.subgroup S Γ).subtype) Set.univ
      {K : ConjClasses Γ | ∀ s : S, MulDistribMulAction.toMulAut S Γ s • K = K} := by
  refine ⟨fun K _ s => ?_, fun K _ K' _ h => ?_, fun K hK => ?_⟩
  · obtain ⟨t, rfl⟩ := ConjClasses.exists_rep K
    rw [ConjClasses.map_mk, MulAut.smul_conjClasses_mk]
    exact congrArg ConjClasses.mk ((FixedPoints.mem_subgroup S Γ _).1 t.property s)
  · obtain ⟨t, rfl⟩ := ConjClasses.exists_rep K
    obtain ⟨t', rfl⟩ := ConjClasses.exists_rep K'
    rw [ConjClasses.map_mk, ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj] at h
    exact ConjClasses.mk_eq_mk_iff_isConj.2
      ((isConj_coe_fixedPoints_subgroup_iff_of_coprime hcop hsolv).1 h)
  · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
    obtain ⟨t, ht, htg⟩ := exists_mem_fixedPoints_subgroup_isConj_of_coprime hcop hsolv fun s => by
      have := hK s
      rwa [MulAut.smul_conjClasses_mk, ConjClasses.mk_eq_mk_iff_isConj] at this
    exact ⟨ConjClasses.mk ⟨t, ht⟩, Set.mem_univ _, ConjClasses.mk_eq_mk_iff_isConj.2 htg⟩

/-- *$`C_{\Gamma}(S)` has as many conjugacy classes as there are {lean}`S`-invariant conjugacy
classes of {lean}`Γ`*, for an action of {lean}`S` on {lean}`Γ` of coprime order with {lean}`S` or
{lean}`Γ` solvable. -/
theorem natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) :
    Nat.card (ConjClasses (FixedPoints.subgroup S Γ)) =
      Nat.card {K : ConjClasses Γ // ∀ s : S, MulDistribMulAction.toMulAut S Γ s • K = K} :=
  (Nat.card_congr (Equiv.Set.univ _).symm).trans
    (Nat.card_congr ((bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime hcop
      hsolv).equiv _))

end Conjugation

section Translation

/-- The invariant case of {forward}`exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime`: if
{lean}`K` is an {lean}`S`-invariant subgroup of order coprime to $`|S|`, with {lean}`S` or {lean}`K`
solvable, and $`g^{-1} \cdot (s \cdot g) \in K` for every $`s`, then $`g K` contains an element
fixed by {lean}`S`. This is Glauberman's lemma for $`K \rtimes S` acting on {lean}`Γ`, {lean}`K` by
right multiplication with the inverse and {lean}`S` through its action: the {lean}`K`-orbit of
{lean}`g` is the coset $`g K`. -/
private theorem exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime_of_smul_mem
    {K : Subgroup Γ} (hK : ∀ s : S, ∀ h ∈ K, s • h ∈ K)
    (hcop : Nat.Coprime (Nat.card S) (Nat.card K))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable K) {g : Γ} (hg : ∀ s : S, g⁻¹ * (s • g) ∈ K) :
    ∃ c ∈ FixedPoints.subgroup S Γ, g⁻¹ * c ∈ K := by
  -- `S` acts on `K` by automorphisms.
  let φ : S →* MulAut K :=
    (MulDistribMulAction.toMulAut S Γ).restrictMulAut K fun s _ hx => hK s _ hx
  have hφ (s : S) (h : K) : ((φ s h : K) : Γ) = s • (h : Γ) :=
    MonoidHom.restrictMulAut_apply_coe _ _ _ s h
  -- `K ⋊ S` acts on `Γ`, `K` by right multiplication with the inverse and `S` through its action.
  let f₁ : K →* Equiv.Perm Γ :=
    (MulAction.toPermHom Γᵐᵒᵖ Γ).comp ((MulEquiv.inv' Γ).toMonoidHom.comp K.subtype)
  let f₂ : S →* Equiv.Perm Γ := MulAction.toPermHom S Γ
  have hf (s : S) : f₁.comp (φ s).toMonoidHom = (MulAut.conj (f₂ s)).toMonoidHom.comp f₁ := by
    ext h z
    simp [f₁, f₂, hφ, smul_mul', smul_inv']
  let _ : MulAction (K ⋊[φ] S) Γ := MulAction.compHom Γ (SemidirectProduct.lift f₁ f₂ hf)
  have hinl (h : K) (z : Γ) : (inl h : K ⋊[φ] S) • z = z * (h : Γ)⁻¹ := by
    simp [MulAction.compHom_smul_def, f₁]
  have hinr (s : S) (z : Γ) : (inr s : K ⋊[φ] S) • z = s • z := by
    simp [MulAction.compHom_smul_def, f₂]
  obtain ⟨x, hx⟩ := exists_forall_inr_smul_inl_smul_eq_of_coprime (φ := φ) hcop hsolv (ω := g)
    fun s => ⟨⟨_, K.inv_mem (hg s)⟩, by simp [hinl, hinr]⟩
  refine ⟨g * (x : Γ)⁻¹, (FixedPoints.mem_subgroup S Γ _).2 fun s => ?_, by simp⟩
  simpa [hinl, hinr] using hx s

/-- *A coset $`g H` with $`s \cdot g \in g H` for all $`s` meets $`C_{\Gamma}(S)`*, for an action of
{lean}`S` on {lean}`Γ` and a subgroup {lean}`H` of order coprime to $`|S|`, with {lean}`S` or
{lean}`H` solvable: if $`g^{-1} \cdot (s \cdot g) \in H` for every $`s`, then $`g H` contains an
element fixed by {lean}`S`. For {lean}`S`-invariant {lean}`H` the hypothesis says exactly that the
coset $`g H` is {lean}`S`-invariant; in general {lean}`H` need not be {lean}`S`-invariant, since the
hypothesis passes to the largest {lean}`S`-invariant subgroup of {lean}`H`. Nothing is assumed about
the order of {lean}`Γ`. -/
theorem exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime {H : Subgroup Γ}
    (hcop : Nat.Coprime (Nat.card S) (Nat.card H))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable H)
    {g : Γ} (hg : ∀ s : S, g⁻¹ * (s • g) ∈ H) :
    ∃ c ∈ FixedPoints.subgroup S Γ, g⁻¹ * c ∈ H := by
  -- Replace `H` by its largest `S`-invariant subgroup `H₀`, which still contains every
  -- `g⁻¹ * (s • g)`.
  let H₀ : Subgroup Γ := ⨅ s : S, H.comap (MulDistribMulAction.toMonoidHom Γ s)
  have hmem {h : Γ} : h ∈ H₀ ↔ ∀ s : S, s • h ∈ H := by simp [H₀]
  have hle : H₀ ≤ H := fun h hh => by simpa using hmem.1 hh 1
  have hg₀ (s : S) : g⁻¹ * (s • g) ∈ H₀ := hmem.2 fun t => by
    have : t • (g⁻¹ * s • g) = (g⁻¹ * t • g)⁻¹ * (g⁻¹ * (t * s) • g) := by
      simp [smul_mul', smul_inv', mul_smul, mul_assoc]
    rw [this]
    exact H.mul_mem (H.inv_mem (hg t)) (hg (t * s))
  obtain ⟨c, hc, hgc⟩ := exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime_of_smul_mem
    (K := H₀) (fun s h hh => hmem.2 fun t => by rw [← mul_smul]; exact hmem.1 hh _)
    (hcop.coprime_dvd_right (Subgroup.card_dvd_of_le hle))
    (hsolv.imp_right fun (_ : Group.IsSolvable H) =>
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle))
    hg₀
  exact ⟨c, hc, hle hgc⟩

end Translation

end FixedPointSubgroup

end TauCeti
