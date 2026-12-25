/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Data.ZMod.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.LinearAlgebra.FreeModule.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting homomorphisms to subgroups of finite index

Let $`H` be a subgroup of a commutative group $`G`, and let $`A` be a commutative group. Every
element $`g` of $`G` has its power $`g^{[G : H]}` in $`H`. When raising to the power $`[G : H]` is a
bijection of $`A`, a homomorphism $`G \to A` is therefore determined by its restriction to $`H`, and
every homomorphism $`H \to A` extends: restriction
$`\operatorname{Hom}(G, A) \to \operatorname{Hom}(H, A)` is a bijection
({forward}`MonoidHom.domRestrictHom_bijective_of_bijective_pow`). For $`A = \mathbb{Z}/n` this
applies as soon as $`[G : H]` is prime to $`n`
({forward}`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`), and relative to a subgroup
$`K \ge H`, every homomorphism $`H \to \mathbb{Z}/n` is the composite with the inclusion of exactly
one homomorphism $`K \to \mathbb{Z}/n` when $`[K : H]` is prime to $`n`
({forward}`AddMonoidHom.comp_inclusion_zmod_bijective_of_coprime`).

For a prime $`p`, a nonzero homomorphism $`\chi : G \to \mathbb{Z}/p` from any group $`G` has kernel
of index $`p`, so for $`H` of index $`p` it vanishes on $`H` exactly when its kernel is $`H`
({forward}`AddMonoidHom.domRestrict_eq_zero_iff_of_index_eq`). For $`p = 2` a homomorphism is
determined by its kernel ({forward}`AddMonoidHom.eq_of_ker_eq_zmod_two`), so restriction to a
subgroup of index two kills exactly two homomorphisms $`G \to \mathbb{Z}/2`: zero and the one with
kernel $`H`.

With $`G = H_1(C; \mathbb{Z})` of a torus $`C`, the homomorphisms $`G \to \mathbb{Z}/2` are the real
flat sign lines on $`C`. A finite connected cover of $`C` is again a torus, and its $`H_1` maps
isomorphically onto a subgroup $`H` of finite index, so the homomorphisms $`H \to \mathbb{Z}/2` are
the sign lines of the cover. These statements then describe the pullback of sign lines along such
covers: covers of odd degree pull them back bijectively, and the double cover defined by a sign line
$`\iota` trivializes exactly $`0` and $`\iota`. When $`G` has rank two, the other two sign lines
$`\chi` and $`\chi + \iota` are exactly those not trivialized, and they have the same pullback
({forward}`TauCeti.setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two`). More generally, the sign
lines that an arbitrary subgroup $`H` of a lattice of rank two trivializes are only $`0`, or $`0`
and one nonzero $`\iota`, or all four
({forward}`TauCeti.domRestrictHom_injective_or_exists_or_forall_eq_zero`).

A homomorphism $`\varphi : \ker \iota \to \mathbb{Z}/2` on the double cover is pulled back from $`G`
exactly when it vanishes at $`g_0 + g_0` for some, equivalently every, $`g_0` with $`\iota g_0 = 1`
({forward}`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`). The sign lines of the double cover
not pulled back from $`C` are those with $`\varphi (g_0 + g_0) = 1`
({forward}`AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne`).

For a homomorphism $`f : G' \to G` with image of finite index and a finite target $`B`, only
finitely many homomorphisms $`G \to B` have a given pullback along $`f`
({forward}`AddMonoidHom.finite_setOf_comp_eq`): for a finite cover of $`C`, finitely many sign lines
of $`C` pull back to a given sign line of the cover. A subgroup whose finite index is divisible by a
prime $`p` lies in the kernel of a nonzero homomorphism to $`\mathbb{Z}/p`
({forward}`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`); for $`p = 2`, a cover of even
degree factors through a double cover. The same holds relative to a subgroup $`L \ge H`, as for
towers of covers: when $`p` divides the finite relative index of $`H` in $`L`, some nonzero
$`\iota : L \to \mathbb{Z}/p` has kernel, read in the ambient group, containing $`H` and of index
$`p` in $`L` ({forward}`AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex`). A
homomorphism on $`L` vanishes on a subgroup $`N \le L` exactly when it vanishes on the image $`H`
of $`N` under the inclusion of $`L` into the ambient group
({forward}`AddMonoidHom.comp_inclusion_eq_zero_iff_of_eq_map`).

## Main results

* {forward}`MonoidHom.domRestrict_eq_comp_subtype`,
  {forward}`MonoidHom.domRestrict_comp_codRestrict`: restriction to a subgroup is composition with
  its inclusion, and undoes a corestriction.
* {forward}`MonoidHom.domRestrictHom_bijective_of_bijective_pow`,
  {forward}`AddMonoidHom.domRestrictHom_bijective_of_bijective_nsmul`: restriction to $`H` is
  bijective when raising to the power $`[G : H]` is bijective on the target.
* {forward}`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`: restriction of homomorphisms to
  $`\mathbb{Z}/n` is bijective when $`[G : H]` is prime to $`n`.
* {forward}`AddMonoidHom.comp_inclusion_zmod_bijective_of_coprime`: the same for composition with
  the inclusion $`H \to K`, when $`[K : H]` is prime to $`n`.
* {forward}`AddMonoidHom.finite_setOf_comp_eq`: finitely many homomorphisms to a finite group have a
  given pullback along a homomorphism with image of finite index.
* {forward}`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`: a subgroup of finite index
  divisible by a prime $`p` lies in the kernel of a nonzero homomorphism to $`\mathbb{Z}/p`.
* {forward}`AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex`: for $`H \le L` of finite
  relative index divisible by a prime $`p`, a kernel of index $`p` in $`L` containing $`H`.
* {forward}`AddMonoidHom.comp_inclusion_eq_zero_iff_of_eq_map`: a homomorphism on $`L` vanishes on
  the image ({name}`AddSubgroup.map`) of $`N` under {name}`AddSubgroup.subtype` of $`L` iff its
  restriction to $`N` vanishes.
* {forward}`AddMonoidHom.domRestrict_ker_add_self`: adding $`\iota` does not change restrictions to
  $`\ker \iota`.
* {forward}`AddMonoidHom.index_ker_zmod`: a nonzero homomorphism to $`\mathbb{Z}/p` has kernel of
  index $`p`.
* {forward}`AddMonoidHom.domRestrict_eq_zero_iff_of_index_eq`: for $`H` of index $`p`, a
  homomorphism to $`\mathbb{Z}/p` vanishes on $`H` iff it is zero or has kernel $`H`.
* {forward}`AddMonoidHom.eq_of_ker_eq_zmod_two`: homomorphisms to $`\mathbb{Z}/2` with equal kernels
  are equal.
* {forward}`AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two`: the homomorphisms to $`\mathbb{Z}/2`
  vanishing on the kernel of a nonzero $`\iota` are $`0` and $`\iota`.
* {forward}`AddMonoidHom.domRestrict_ker_eq_domRestrict_ker_iff_zmod_two`: the homomorphisms to
  $`\mathbb{Z}/2` restricting to the kernel of a nonzero $`\iota` like $`\chi_0` are $`\chi_0` and
  $`\chi_0 + \iota`.
* {forward}`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`: a homomorphism
  $`\ker \iota \to \mathbb{Z}/2` is a restriction exactly when it vanishes at $`g_0 + g_0`, for
  $`\iota g_0 = 1`.
* {forward}`AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne`: a
  homomorphism $`\ker \iota \to \mathbb{Z}/2` that is not a restriction is $`1` at $`g_0 + g_0` for
  some $`\iota g_0 = 1`.
* {forward}`TauCeti.setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two`: on a lattice of rank two,
  the homomorphisms to $`\mathbb{Z}/2` not vanishing on the kernel of a nonzero $`\iota` are $`\chi`
  and $`\chi + \iota`.
* {forward}`TauCeti.domRestrictHom_injective_or_exists_or_forall_eq_zero`: on a lattice of rank two,
  the homomorphisms to $`\mathbb{Z}/2` vanishing on a subgroup are $`0` alone, $`0` and one nonzero
  $`\iota`, or all of them.
-/

public section

namespace MonoidHom

/-- Restricting a homomorphism to a subgroup {lean}`H` is composing it with the inclusion of
{lean}`H`. -/
@[to_additive /-- Restricting a homomorphism to an additive subgroup {lean}`H` is composing it with
the inclusion of {lean}`H`. -/]
theorem domRestrict_eq_comp_subtype {G N : Type*} [Group G] [MulOneClass N] (f : G →* N)
    (H : Subgroup G) : f.domRestrict H = f.comp H.subtype :=
  rfl

/-- Restricting {lean}`g` to {lean}`s` after corestricting {lean}`f` to {lean}`s` gives back the
composite $`g \circ f`. -/
@[to_additive (attr := simp) /-- Restricting {lean}`g` to {lean}`s` after corestricting {lean}`f` to
{lean}`s` gives back the composite $`g \circ f`. -/]
theorem domRestrict_comp_codRestrict {M N P S : Type*} [MulOneClass M] [MulOneClass N]
    [MulOneClass P] [SetLike S N] [SubmonoidClass S N] (g : N →* P) (f : M →* N) (s : S)
    (h : ∀ x, f x ∈ s) : (g.domRestrict s).comp (f.codRestrict s h) = g.comp f :=
  rfl

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- If raising to the power $`[G : H]` is a bijection of the commutative group {lean}`A`, then
restriction of homomorphisms {lean}`G →* A` to the subgroup {lean}`H` is a bijection. -/
@[to_additive /-- If multiplication by $`[G : H]` is a bijection of the commutative group {lean}`A`,
then restriction of homomorphisms {lean}`G →+ A` to the subgroup {lean}`H` is a bijection. -/]
theorem domRestrictHom_bijective_of_bijective_pow (H : Subgroup G)
    (hA : Function.Bijective (powMonoidHom (α := A) H.index)) :
    Function.Bijective (domRestrictHom H A) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun χ hχ ↦ ?_, fun ψ ↦ ?_⟩
  · ext g
    apply hA.1
    have := DFunLike.congr_fun hχ ⟨_, H.pow_index_mem g⟩
    simpa [map_pow] using this
  · let e := MulEquiv.ofBijective (powMonoidHom (α := A) H.index) hA
    refine ⟨(e.symm : A →* A).comp
      (ψ.comp ((powMonoidHom H.index).codRestrict H fun g ↦ by simpa using H.pow_index_mem g)), ?_⟩
    ext h
    refine e.symm_apply_eq.2 ?_
    simp only [e, MulEquiv.ofBijective_apply, powMonoidHom_apply, ← map_pow]
    exact congrArg ψ (Subtype.ext (by simp))

end MonoidHom

namespace AddMonoidHom

section Comm

variable {G : Type*} [AddCommGroup G]

/-- If the index of {lean}`H` is prime to {lean}`n`, restriction of homomorphisms
$`G \to \mathbb{Z}/n` to {lean}`H` is a bijection. -/
theorem domRestrictHom_zmod_bijective_of_coprime {n : ℕ} (H : AddSubgroup G)
    (h : H.index.Coprime n) : Function.Bijective (domRestrictHom H (ZMod n)) := by
  refine domRestrictHom_bijective_of_bijective_nsmul H ?_
  have : (nsmulAddMonoidHom (α := ZMod n) H.index : ZMod n → ZMod n) =
      ((ZMod.unitOfCoprime _ h : ZMod n) * ·) := by
    ext a
    simp [nsmul_eq_mul]
  rw [this]
  exact (Units.mulLeft _).bijective

/-- If $`H \le K` and the relative index $`[K : H]` is prime to {lean}`n`, every homomorphism
$`H \to \mathbb{Z}/n` is the composite with the inclusion $`H \to K` of exactly one homomorphism
$`K \to \mathbb{Z}/n`. -/
theorem comp_inclusion_zmod_bijective_of_coprime {n : ℕ} {H K : AddSubgroup G} (h : H ≤ K)
    (hc : (H.relIndex K).Coprime n) :
    Function.Bijective fun ψ : K →+ ZMod n ↦ ψ.comp (AddSubgroup.inclusion h) := by
  set e := AddSubgroup.addSubgroupOfEquivOfLe h
  have hcomp : (fun ψ : K →+ ZMod n ↦ ψ.comp (AddSubgroup.inclusion h)) =
      (fun φ ↦ φ.comp e.symm.toAddMonoidHom) ∘ domRestrictHom (H.addSubgroupOf K) (ZMod n) := by
    ext ψ x
    exact congrArg ψ (Subtype.ext (by simp [e]))
  rw [hcomp]
  exact (Function.bijective_iff_has_inverse.2 ⟨fun φ ↦ φ.comp e.toAddMonoidHom,
    fun φ ↦ by ext; simp, fun φ ↦ by ext; simp⟩).comp
    (domRestrictHom_zmod_bijective_of_coprime _ hc)

/-- *Homomorphisms on a double cover pulled back from the base.* Let {lean}`ι : G →+ ℤ/2` and
$`g_0 : G` with {lean}`ι g₀ = 1`, so that {lean}`ker ι` has index two and {lean}`g₀ + g₀ ∈ ker ι`. A
homomorphism {lean}`φ : ker ι →+ ℤ/2` is the restriction of a homomorphism $`G \to \mathbb{Z}/2` if
and only if it vanishes at $`g_0 + g_0`. -/
theorem exists_domRestrict_ker_eq_iff_zmod_two {ι : G →+ ZMod 2} {g₀ : G} (hg₀ : ι g₀ = 1)
    {φ : ι.ker →+ ZMod 2} :
    (∃ χ : G →+ ZMod 2, χ.domRestrict ι.ker = φ) ↔
      φ ⟨g₀ + g₀, add_self_mem_ker_zmod_two ι g₀⟩ = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨χ, rfl⟩
    simpa using add_self_mem_ker_zmod_two χ g₀
  -- The extension is `g ↦ φ (g - n • g₀)` with `n ∈ {0, 1}` the value of `ι g`. It is additive
  -- because the two corrections at `g` and `g'` add up to that at `g + g'` plus a multiple of
  -- `g₀ + g₀`, where `φ` vanishes.
  have hmem : ∀ g, g - (ι g).val • g₀ ∈ ι.ker := fun g ↦ by simp [hg₀]
  refine ⟨AddMonoidHom.mk' (fun g ↦ φ ⟨_, hmem g⟩) fun g g' ↦ ?_, ?_⟩
  · have e : (⟨_, hmem (g + g')⟩ : ι.ker) = ⟨_, hmem g⟩ + ⟨_, hmem g'⟩ +
        (((ι g).val + (ι g').val) / 2) • ⟨g₀ + g₀, add_self_mem_ker_zmod_two ι g₀⟩ := by
      ext
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, map_add, ZMod.val_add]
      have key : (((ι g).val + (ι g').val) % 2) • g₀ =
          (ι g).val • g₀ + (ι g').val • g₀ - (((ι g).val + (ι g').val) / 2) • (g₀ + g₀) := by
        rw [← add_nsmul]
        generalize (ι g).val + (ι g').val = n
        have hn : n • g₀ = (n % 2 + n / 2 * 2) • g₀ := by rw [Nat.mod_add_div']
        rw [hn]
        module
      rw [key]
      abel
    rw [e, map_add, map_nsmul, h, smul_zero, add_zero, map_add]
  · ext ⟨g, hg⟩
    simp [mem_ker.1 hg]

/-- *Homomorphisms on a double cover not pulled back from the base.* If {lean}`φ : ker ι →+ ℤ/2` is
not the restriction of any homomorphism $`G \to \mathbb{Z}/2`, then {lean}`ι` is nonzero (otherwise
{lean}`φ` is the restriction of itself), so $`\iota g_0 = 1` for some $`g_0`, and
$`\varphi (g_0 + g_0) = 1` ({name}`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`). -/
theorem exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne {ι : G →+ ZMod 2}
    {φ : ι.ker →+ ZMod 2} (hφ : ∀ χ : G →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) :
    ∃ g₀ : G, ι g₀ = 1 ∧ φ ⟨g₀ + g₀, add_self_mem_ker_zmod_two ι g₀⟩ = 1 := by
  rcases eq_or_ne ι 0 with rfl | hι
  · exact (hφ (φ.comp ((AddMonoidHom.id G).codRestrict _ fun g ↦ by simp)) (by ext; simp)).elim
  obtain ⟨g₀, hg₀⟩ := ι.exists_eq_one_of_ne_zero hι
  exact ⟨g₀, hg₀, ZMod.ne_zero_iff_eq_one.1 fun h ↦
    ((exists_domRestrict_ker_eq_iff_zmod_two hg₀).2 h).elim fun χ hχ ↦ hφ χ hχ⟩

/-- *A character to $`\mathbb{Z}/p` for a subgroup of index divisible by {lean}`p`.* For a prime
{lean}`p` dividing the finite index of {lean}`H`, the subgroup {lean}`H` lies in the kernel of a
nonzero homomorphism $`\iota : G \to \mathbb{Z}/p`. For $`p = 2`, a cover of even degree factors
through a double cover. -/
theorem exists_ne_zero_le_ker_zmod_of_dvd_index {p : ℕ} [Fact p.Prime] {H : AddSubgroup G}
    [H.FiniteIndex] (h : p ∣ H.index) : ∃ ι : G →+ ZMod p, ι ≠ 0 ∧ H ≤ ι.ker := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- By Cauchy's theorem `G ⧸ H` has an element `q` of order `p`.
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := G ⧸ H) p
    (by rwa [← AddSubgroup.index_eq_card])
  -- Multiplication by `p` kills `q ≠ 0`, so it is not injective on the finite group `G ⧸ H`,
  -- hence not onto.
  obtain ⟨y, hy⟩ : ∃ y : G ⧸ H, y ∉ (nsmulAddMonoidHom p : G ⧸ H →+ G ⧸ H).range := by
    by_contra! hall
    have hinj := Finite.injective_iff_surjective.2 fun y ↦ AddMonoidHom.mem_range.1 (hall y)
    have hq0 : q = 0 := hinj (by
      simp only [nsmulAddMonoidHom_apply, smul_zero]
      rw [← hq, addOrderOf_nsmul_eq_zero])
    rw [hq0, addOrderOf_zero] at hq
    exact (Fact.out : p.Prime).one_lt.ne hq
  set N := (nsmulAddMonoidHom p : G ⧸ H →+ G ⧸ H).range
  -- The quotient by the `p`-th multiples is killed by `p`, and the class of `y` in it is nonzero;
  -- `ι` comes from a homomorphism to `ℤ/p` on it not vanishing there.
  have hy' : (y : (G ⧸ H) ⧸ N) ≠ 0 := by rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero (n := p) (fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H x => rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨x, rfl⟩) hy'
  refine ⟨ψ.comp ((QuotientAddGroup.mk' N).comp (QuotientAddGroup.mk' H)), ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact fun h0 ↦ hψ (by simpa using DFunLike.congr_fun h0 g)
  · simp [(QuotientAddGroup.eq_zero_iff g).2 hg]

end Comm

variable {G : Type*} [AddGroup G]

/-- *Finitely many homomorphisms with a given pullback.* Let {lean}`f : G' →+ G` have image of
finite index and let {lean}`B` be finite. Then only finitely many homomorphisms $`\chi : G \to B`
have a given pullback $`\chi \circ f = \varphi`. For a finite cover of a torus, with {lean}`f` the
inclusion of the lattice of the cover and $`B = \mathbb{Z}/2`, these are the sign characters of the
torus restricting to {lean}`φ`. -/
theorem finite_setOf_comp_eq {G' B : Type*} [AddGroup G'] [AddMonoid B] [Finite B]
    (f : G' →+ G) [f.range.FiniteIndex] (φ : G' →+ B) :
    {χ : G →+ B | χ.comp f = φ}.Finite := by
  refine Set.Finite.of_finite_image (f := fun χ (q : G ⧸ f.range) ↦ χ q.out) (Set.toFinite _) ?_
  intro χ (hχ : χ.comp f = φ) χ' (hχ' : χ'.comp f = φ) h
  ext g
  -- `g` is the representative of its coset plus an element `f x` of the image.
  obtain ⟨x, hx⟩ : -(g : G ⧸ f.range).out + g ∈ f.range :=
    QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
  have hg : g = (g : G ⧸ f.range).out + f x := by rw [hx, add_neg_cancel_left]
  have hfx : χ (f x) = χ' (f x) := by
    rw [← AddMonoidHom.comp_apply, hχ, ← hχ', AddMonoidHom.comp_apply]
  have hout : χ (g : G ⧸ f.range).out = χ' (g : G ⧸ f.range).out := congrFun h _
  rw [hg, map_add, map_add, hfx, hout]

/-- Adding a homomorphism {lean}`ι` does not change the restriction of a homomorphism to the kernel
of {lean}`ι`. -/
@[simp]
theorem domRestrict_ker_add_self {A : Type*} [AddCommGroup A] (χ ι : G →+ A) :
    (χ + ι).domRestrict ι.ker = χ.domRestrict ι.ker := by
  ext x
  simp [mem_ker.1 x.property]

/-- A nonzero homomorphism to $`\mathbb{Z}/p`, for a prime {lean}`p`, has kernel of index {lean}`p`.
-/
theorem index_ker_zmod {p : ℕ} [Fact p.Prime] {χ : G →+ ZMod p} (hχ : χ ≠ 0) :
    χ.ker.index = p := by
  rw [AddSubgroup.index_ker]
  have hdvd : Nat.card χ.range ∣ p := by
    simpa using χ.range.card_addSubgroup_dvd_card
  refine ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left fun h ↦ hχ ?_
  exact range_eq_bot_iff.1 (AddSubgroup.card_eq_one.1 h)

/-- For a subgroup {lean}`H` of prime index {lean}`p`, a homomorphism to $`\mathbb{Z}/p` vanishes on
{lean}`H` if and only if it is zero or its kernel is {lean}`H`. -/
theorem domRestrict_eq_zero_iff_of_index_eq {p : ℕ} [Fact p.Prime] {H : AddSubgroup G}
    (hH : H.index = p) {χ : G →+ ZMod p} : χ.domRestrict H = 0 ↔ χ = 0 ∨ χ.ker = H := by
  have hle : χ.domRestrict H = 0 ↔ H ≤ χ.ker := by
    simp [IsMemLE.le_iff_mem_imp_mem]
  rw [hle]
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hχ ↦ le_antisymm ?_ h, ?_⟩
  · have hmul := AddSubgroup.relIndex_mul_index h
    rw [index_ker_zmod hχ, hH] at hmul
    exact AddSubgroup.relIndex_eq_one.1
      (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (by rw [hmul, one_mul]))
  · rintro (rfl | h)
    · simp
    · exact h.ge

/-- Two homomorphisms to $`\mathbb{Z}/2` with the same kernel are equal. -/
theorem eq_of_ker_eq_zmod_two {χ ψ : G →+ ZMod 2} (h : χ.ker = ψ.ker) : χ = ψ := by
  ext g
  have hg : χ g = 0 ↔ ψ g = 0 := by simpa using SetLike.ext_iff.1 h g
  revert hg
  generalize χ g = a
  generalize ψ g = b
  revert a b
  decide

/-- The homomorphisms to $`\mathbb{Z}/2` that vanish on the kernel of a nonzero homomorphism
$`\iota : G \to \mathbb{Z}/2` are $`0` and {lean}`ι`. -/
theorem domRestrict_ker_eq_zero_iff_zmod_two {ι χ : G →+ ZMod 2} (hι : ι ≠ 0) :
    χ.domRestrict ι.ker = 0 ↔ χ = 0 ∨ χ = ι := by
  rw [domRestrict_eq_zero_iff_of_index_eq (index_ker_zmod hι)]
  exact or_congr_right ⟨eq_of_ker_eq_zmod_two, fun h ↦ h ▸ rfl⟩

/-- The homomorphisms to $`\mathbb{Z}/2` with the same restriction as {lean}`χ₀` to the kernel of a
nonzero $`\iota : G \to \mathbb{Z}/2` are {lean}`χ₀` and $`\chi_0 + \iota`. -/
theorem domRestrict_ker_eq_domRestrict_ker_iff_zmod_two {ι χ χ₀ : G →+ ZMod 2} (hι : ι ≠ 0) :
    χ.domRestrict ι.ker = χ₀.domRestrict ι.ker ↔ χ = χ₀ ∨ χ = χ₀ + ι := by
  rw [← sub_eq_zero, ← domRestrictHom_apply, ← domRestrictHom_apply, ← map_sub,
    domRestrictHom_apply, domRestrict_ker_eq_zero_iff_zmod_two hι, sub_eq_zero,
    sub_eq_iff_eq_add']

/-- A homomorphism on {lean}`L` vanishes on a subgroup $`H \le L` of the ambient group that is the
image of a subgroup {lean}`N` of {lean}`L` exactly when its restriction to {lean}`N` vanishes. -/
theorem comp_inclusion_eq_zero_iff_of_eq_map {A : Type*} [AddZeroClass A] {H L : AddSubgroup G}
    {N : AddSubgroup L} (hH : H = N.map L.subtype) (hHL : H ≤ L) (ψ : L →+ A) :
    ψ.comp (AddSubgroup.inclusion hHL) = 0 ↔ ψ.domRestrict N = 0 := by
  constructor
  · intro h
    ext ⟨g, hg⟩
    exact DFunLike.congr_fun h ⟨g, hH ▸ AddSubgroup.mem_map_of_mem L.subtype hg⟩
  · intro h
    ext ⟨g, hg⟩
    obtain ⟨g', hg', rfl⟩ := AddSubgroup.mem_map.1 (hH ▸ hg)
    exact DFunLike.congr_fun h ⟨g', hg'⟩

/-- *A subgroup of index {lean}`p` between {lean}`H` and {lean}`L`.* For subgroups $`H \le L` of a
commutative group with finite relative index divisible by a prime {lean}`p`, there is a nonzero
$`\iota : L \to \mathbb{Z}/p` whose kernel, read as a subgroup of the ambient group, contains
{lean}`H` and has index {lean}`p` in {lean}`L`. For $`p = 2`, a cover of even degree factors through
the double cover cut out by $`\iota`. -/
theorem exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex {G : Type*} [AddCommGroup G] {p : ℕ}
    [Fact p.Prime] {H L : AddSubgroup G} (hHL : H ≤ L) (hH : H.relIndex L ≠ 0)
    (h : p ∣ H.relIndex L) :
    ∃ ι : L →+ ZMod p, ι ≠ 0 ∧ H ≤ ι.ker.map L.subtype ∧ (ι.ker.map L.subtype).relIndex L = p := by
  have : (H.addSubgroupOf L).FiniteIndex := ⟨hH⟩
  obtain ⟨ι, hι, hle⟩ := exists_ne_zero_le_ker_zmod_of_dvd_index (H := H.addSubgroupOf L) h
  refine ⟨ι, hι, fun x hx ↦ AddSubgroup.mem_map.2
    ⟨⟨x, hHL hx⟩, hle (AddSubgroup.mem_addSubgroupOf.2 hx), rfl⟩, ?_⟩
  -- The relative index of the image of `ker ι` in `L` is the index of `ker ι`.
  have hmap := AddSubgroup.relIndex_map_map_of_injective ι.ker ⊤ L.subtype_injective
  rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype,
    AddSubgroup.relIndex_top_right] at hmap
  rw [hmap, index_ker_zmod hι]

end AddMonoidHom

namespace TauCeti

open Module

variable {Λ : Type*} [AddCommGroup Λ]

/-- *Pullback to the double cover.* On a lattice of rank two, let {lean}`ι` be a nonzero
homomorphism to $`\mathbb{Z}/2` and {lean}`χ` one that does not vanish on $`\ker \iota`. Then the
homomorphisms to $`\mathbb{Z}/2` that do not vanish on $`\ker \iota` are exactly {lean}`χ` and
$`\chi + \iota`, which have the same restriction to $`\ker \iota` by
{name}`AddMonoidHom.domRestrict_ker_add_self`. -/
theorem setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (h : finrank ℤ Λ = 2) {ι χ : Λ →+ ZMod 2} (hι : ι ≠ 0) (hχ : χ.domRestrict ι.ker ≠ 0) :
    {ψ : Λ →+ ZMod 2 | ψ.domRestrict ι.ker ≠ 0} = {χ, χ + ι} := by
  obtain ⟨hχ₀, hχι⟩ : χ ≠ 0 ∧ χ ≠ ι := by
    simpa [not_or] using (AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι).not.1 hχ
  have := nodup_addMonoidHom_zmod_two hι hχ₀ hχι
  ext ψ
  rcases addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two h hι hχ₀ hχι ψ
    with rfl | rfl | rfl | rfl <;>
    simp_all [AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι,
      eq_comm (a := (0 : Λ →+ ZMod 2))]

/-- *The homomorphisms to $`\mathbb{Z}/2` vanishing on a subgroup of a lattice of rank two.* For a
subgroup {lean}`H` of a lattice {lean}`Λ` of rank two, the homomorphisms $`\Lambda \to \mathbb{Z}/2`
vanishing on {lean}`H` form a subgroup of the four homomorphisms $`\Lambda \to \mathbb{Z}/2`, so
they are

* only $`0`, and restriction to {lean}`H` is injective: this is the case $`H + 2\Lambda = \Lambda`;
* exactly $`0` and one nonzero $`\iota`: the case $`H + 2\Lambda = \ker \iota`; or
* all four: the case $`H \le 2\Lambda`. -/
theorem domRestrictHom_injective_or_exists_or_forall_eq_zero [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (h : finrank ℤ Λ = 2) (H : AddSubgroup Λ) :
    Function.Injective (AddMonoidHom.domRestrictHom H (ZMod 2)) ∨
      (∃ ι : Λ →+ ZMod 2, ι ≠ 0 ∧
        ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 ↔ ψ = 0 ∨ ψ = ι) ∨
      ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 := by
  by_cases h₁ : ∃ ι : Λ →+ ZMod 2, ι ≠ 0 ∧ ι.domRestrict H = 0
  swap
  · refine Or.inl <| (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ by_contra fun hne ↦ h₁ ⟨ψ, hne, hψ⟩
  obtain ⟨ι, hι, hιH⟩ := h₁
  refine Or.inr ?_
  by_cases h₂ : ∃ χ : Λ →+ ZMod 2, χ ≠ 0 ∧ χ ≠ ι ∧ χ.domRestrict H = 0
  · -- Two distinct nonzero homomorphisms vanish on `H`, hence so does their sum, the fourth.
    obtain ⟨χ, hχ₀, hχι, hχH⟩ := h₂
    refine Or.inr fun ψ ↦ ?_
    rcases addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two h hι hχ₀ hχι ψ
      with rfl | rfl | rfl | rfl
    · simp
    · exact hιH
    · exact hχH
    · simpa [hχH, hιH] using map_add (AddMonoidHom.domRestrictHom H (ZMod 2)) χ ι
  · refine Or.inl ⟨ι, hι, fun ψ ↦ ⟨fun hψ ↦ ?_, ?_⟩⟩
    · by_contra hne
      rw [not_or] at hne
      exact h₂ ⟨ψ, hne.1, hne.2, hψ⟩
    · rintro (rfl | rfl)
      · simp
      · exact hιH

end TauCeti
