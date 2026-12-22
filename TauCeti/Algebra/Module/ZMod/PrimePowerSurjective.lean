/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Group.Submonoid.Membership
import TauCeti.Data.ZMod.Cast
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjectivity onto {forward_lean}`(ι → ZMod (p ^ ν))` from reduction modulo $`p`

In {forward_lean}`ZMod (p ^ ν)`, the element {forward_lean}`(p : ZMod (p ^ ν))` is nilpotent
($`p^{\nu} = 0`). Consequently, for any index type $`\iota` (not necessarily finite) and any
$`p \nu : \mathbb{N}`, if an additive submonoid $`S` of {forward_lean}`ι → ZMod (p ^ ν)` surjects
onto {forward_lean}`ι → ZMod p` under coordinatewise {name}`ZMod.cast`, then every
{forward_lean}`(v : ι → ZMod (p ^ ν))` is congruent modulo $`p^k` to an element of $`S` for all $`k`
by induction on $`k`, and taking $`k = \nu` gives $`S = \top`
({forward}`AddSubmonoid.eq_top_of_surjective_cast`, via the general nilpotent lifting lemma
{name}`AddSubmonoid.eq_top_of_forall_exists_add_nsmul`).

It follows immediately that an additive homomorphism $`f` from $`A` to
{forward_lean}`ι → ZMod (p ^ ν)` is surjective as soon as its reduction modulo $`p` is surjective
({forward}`AddMonoidHom.surjective_of_surjective_cast`). When $`p` is prime and $`\iota` is finite,
a family $`(\psi_i)_{i \in \iota}`, additive maps from $`A` to {forward_lean}`ZMod (p ^ ν)`, whose
reductions modulo $`p` are {forward_lean}`ZMod p`-linearly independent induces a surjective map
$`a \mapsto (\psi_i(a))_{i \in \iota}` ({forward}`LinearIndependent.surjective_pi_of_cast`).

## Main results

* {forward}`AddSubmonoid.eq_top_of_surjective_cast`: an additive submonoid of
  {forward_lean}`ι → ZMod (p ^ ν)` surjecting onto {forward_lean}`ι → ZMod p` under coordinatewise
  {name}`ZMod.cast` equals $`\top`.
* {forward}`AddMonoidHom.surjective_of_surjective_cast`: an additive homomorphism from $`A` to
  {forward_lean}`ι → ZMod (p ^ ν)` is surjective if its reduction modulo $`p` is surjective.
* {forward}`LinearIndependent.surjective_pi_of_cast`: for prime $`p` and finite $`\iota`, a family
  of additive homomorphisms $`(\psi_i)_{i \in \iota}`, additive maps from $`A` to
  {forward_lean}`ZMod (p ^ ν)`, whose reductions modulo $`p` are {forward_lean}`ZMod p`-linearly
  independent gives a surjective map {forward_lean}`A → (ι → ZMod (p ^ ν))`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/Congruences/FirstOrder/TrianglePrimes.lean][TrianglePrimes] (the source's surjectivity
lemma for linearly independent reductions in its New.Selmer namespace), generalized by dropping
{forward_lean}`[Fact (Nat.Prime p)]`, $`0 < \nu`, and {forward_lean}`[Finite ι]` from the lifting
criterion (replacing Nakayama's lemma by direct nilpotent induction on $`p^k`), weakening
{forward_lean}`[Group A]` to {forward_lean}`[AddZeroClass A]` (and {name}`AddSubgroup` to
{name}`AddSubmonoid`), and dropping $`0 < \nu` and {forward_lean}`[Fintype ι]` (to
{forward_lean}`[Finite ι]`) in the linear-independence corollary.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TrianglePrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/TrianglePrimes.lean
-/

public section

/-- An additive submonoid {lean}`S` of {lean}`ι → ZMod (p ^ ν)` that surjects onto
{lean}`ι → ZMod p` under coordinatewise {name}`ZMod.cast` is all of {lean}`ι → ZMod (p ^ ν)`. -/
theorem AddSubmonoid.eq_top_of_surjective_cast {p ν : ℕ} {ι : Type*}
    (S : AddSubmonoid (ι → ZMod (p ^ ν)))
    (hsurj : Function.Surjective fun w : S ↦ fun i ↦ ((w.val i).cast : ZMod p)) :
    S = ⊤ := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim S ⊤
  rcases Nat.eq_zero_or_pos p with rfl | -
  · generalize hm : (0 : ℕ) ^ ν = m at S hsurj
    obtain rfl : m = 0 := hm.symm.trans (zero_pow hν.ne')
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨w, hw⟩, hvw⟩ := hsurj fun i ↦ (v i).cast
    have heq : w = v := funext fun i ↦ by simpa only [ZMod.cast_id] using congrFun hvw i
    exact heq ▸ hw
  refine S.eq_top_of_forall_exists_add_nsmul (p := p) (k := ν) (fun v ↦ ?_) fun t ↦
    funext fun i ↦ by simp [Pi.smul_apply, nsmul_eq_mul]
  obtain ⟨⟨w, hw⟩, hvw⟩ := hsurj fun i ↦ (v i).cast
  choose t ht using fun i ↦
    (ZMod.cast_eq_cast_iff_natCast_dvd_sub (dvd_pow_self p hν.ne') (v i) (w i)).mp
      (congrFun hvw i).symm
  refine ⟨w, hw, t, funext fun i ↦ ?_⟩
  simp [nsmul_eq_mul, ← ht i]

/-- An additive homomorphism {lean}`f : A →+ ι → ZMod (p ^ ν)` is surjective if its reduction modulo
{lean}`p` is surjective. -/
theorem AddMonoidHom.surjective_of_surjective_cast {p ν : ℕ} {A ι : Type*} [AddZeroClass A]
    (f : A →+ ι → ZMod (p ^ ν))
    (hsurj : Function.Surjective fun a i ↦ ((f a i).cast : ZMod p)) :
    Function.Surjective f :=
  AddMonoidHom.mrange_eq_top.mp <| (AddMonoidHom.mrange f).eq_top_of_surjective_cast fun v ↦
    let ⟨a, ha⟩ := hsurj v
    ⟨⟨f a, AddMonoidHom.mem_mrange.mpr ⟨a, rfl⟩⟩, ha⟩

/-- For a prime {lean}`p` and a finite family {lean}`ψ : ι → A →+ ZMod (p ^ ν)` of additive
homomorphisms, if their reductions modulo {lean}`p` are {lean}`ZMod p`-linearly independent, then
{lean}`fun a i ↦ ψ i a` is surjective onto {lean}`ι → ZMod (p ^ ν)`. -/
theorem LinearIndependent.surjective_pi_of_cast {p ν : ℕ} [Fact p.Prime] {A ι : Type*}
    [AddZeroClass A] [Finite ι] {ψ : ι → A →+ ZMod (p ^ ν)}
    (h : LinearIndependent (ZMod p) fun i a ↦ ((ψ i a).cast : ZMod p)) :
    Function.Surjective fun a i ↦ ψ i a := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact fun v ↦ ⟨0, Subsingleton.elim _ v⟩
  let f : A →+ ι → ZMod (p ^ ν) := AddMonoidHom.pi ψ
  refine f.surjective_of_surjective_cast ?_
  let red : ZMod (p ^ ν) →+ ZMod p :=
    (ZMod.castHom (dvd_pow_self p hν.ne') (ZMod p)).toAddMonoidHom
  let g : A →+ ι → ZMod p := AddMonoidHom.pi fun i ↦ red.comp (ψ i)
  have hg (a : A) : g a = fun i ↦ ((ψ i a).cast : ZMod p) :=
    funext fun i ↦ by simp [g, red, ZMod.castHom_apply]
  intro v
  have hv : v ∈ Submodule.span (ZMod p) (Set.range (flip fun i a ↦ ((ψ i a).cast : ZMod p))) := by
    rw [span_flip_eq_top_iff_linearIndependent.2 h]
    exact Submodule.mem_top
  have hm : v ∈ AddMonoidHom.mrange g := by
    refine Submodule.span_induction (fun _ hx ↦ ?_) (AddMonoidHom.mrange g).zero_mem
      (fun _ _ _ _ hx hy ↦ (AddMonoidHom.mrange g).add_mem hx hy) (fun c x _ hx ↦ ?_) hv
    · rcases hx with ⟨a, rfl⟩
      exact AddMonoidHom.mem_mrange.mpr ⟨a, hg a⟩
    · have hc : c • x = c.val • x := by ext i; simp [nsmul_eq_mul]
      rw [hc]
      exact (AddMonoidHom.mrange g).nsmul_mem hx c.val
  obtain ⟨a, ha⟩ := AddMonoidHom.mem_mrange.mp hm
  exact ⟨a, by simpa only [f, AddMonoidHom.pi_apply, hg] using ha⟩
