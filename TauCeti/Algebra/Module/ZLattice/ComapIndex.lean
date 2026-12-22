/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.Torsion.Int
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.FreeModule.Int
import Mathlib.LinearAlgebra.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a lattice in its preimage under a linear map

Let $`L` be a full lattice in a finite-dimensional real normed space $`E` and $`f` a linear
endomorphism of $`E` with $`f L \subseteq L`. Then $`L` lies in its preimage
$`f^{-1} L` ({name}`ZLattice.comap` over $`\mathbb{R}`), and the index of $`L` in $`f^{-1} L`, in
the sense of {name}`Nat.card`, is $`|\det f|`
({forward}`ZLattice.natCard_quotient_comap_eq_abs_det`). When $`\det f \ne 0`, $`f` is bijective,
as $`E` is finite-dimensional, so it maps $`f^{-1} L` onto $`L` and $`L` onto $`f L`; the
relative index of $`L` in $`f^{-1} L` is then that of $`f L` in $`L`, the absolute value of the
determinant of the integer matrix of $`f` on a $`\mathbb{Z}`-basis of $`L`
({name}`LinearMap.index_range_eq_natAbs_det_toMatrix`), which is $`\det f`
({name}`ZLattice.det_eq_intCast_det_restrict`). More generally, over any normed field $`K` and with
no finite-dimensionality assumption on $`E`, if $`f` is injective and $`f L \subseteq L` for a
finitely generated subgroup $`L`, then $`f^{-1} L / L` is finite
({forward}`ZLattice.finite_quotient_comap_of_injective`): $`f` embeds $`f^{-1} L / L` into
$`L / f L`. In finite dimension this gives the product equivalence
$`L \times (f^{-1} L / L) \simeq L` ({forward}`ZLattice.comapProdEquiv`). When $`\det f = 0`, the
quotient $`f^{-1} L / (f^{-1} L \cap L)` is infinite
({forward}`ZLattice.infinite_quotient_comap_of_det_eq_zero`, for any countable subgroup $`L` and
without assuming $`f L \subseteq L`): the preimage contains the uncountable kernel of $`f` while
$`L` is countable. When $`f L \subseteq L`, this quotient is $`f^{-1} L / L` and its
{name}`Nat.card` is $`0`, which is $`|\det f|`. Hence an injective $`f` with $`f L \subseteq L`
reflects torsion points modulo $`L`: if $`f(x)` is one, so is $`x`
({forward}`ZLattice.mem_torsionPoints_of_map_mem`), as $`\#(f^{-1} L / L)` kills $`f^{-1} L` modulo
$`L`.

Let now $`E` be a finite-dimensional complex normed space, $`L` a full lattice in $`E` and $`f` a
complex linear endomorphism, and assume $`f L \subseteq L`. The real determinant of $`f` is
$`|\det f|^2`, so $`\#(f^{-1} L / L) = \operatorname{normSq}(\det f)`
({forward}`ZLattice.natCard_quotient_comap_eq_normSq_det`), while finiteness for injective $`f` is
already given by {forward}`ZLattice.finite_quotient_comap_of_injective`. As $`f L \subseteq L`, $`f`
induces an endomorphism of the complex torus $`E / L`, whose kernel is $`f^{-1} L / L`: when
$`\det f \ne 0`, the formula gives its order; when $`\det f = 0`, that kernel is infinite and both
sides are $`0`.

## Main results

* {forward}`ZLattice.finite_quotient_comap_of_injective`: $`f^{-1} L / L` is finite for any
  injective $`f` with $`f L \subseteq L` and finitely generated $`L` (without
  finite-dimensionality).
* {forward}`ZLattice.infinite_quotient_comap_of_det_eq_zero`: $`f^{-1} L / (f^{-1} L \cap L)` is
  infinite when $`\det f = 0`, for a countable subgroup $`L`.
* {forward}`ZLattice.natCard_quotient_comap_eq_abs_det`: $`\#(f^{-1} L / L) = |\det f|` for a full
  lattice $`L` in finite dimension with $`f L \subseteq L`.
* {forward}`ZLattice.mem_torsionPoints_of_map_mem`: an injective $`f` with $`f L \subseteq L`
  reflects torsion points modulo $`L`.
* {forward}`ZLattice.natCard_quotient_comap_eq_normSq_det`: $`\#(f^{-1} L / L) = |\det f|^2` for a
  full lattice $`L` in a finite-dimensional complex space and a complex linear $`f` with
  $`f L \subseteq L`.
* {forward}`ZLattice.comapProdEquiv`: product equivalence $`L \times (f^{-1} L / L) \simeq L`,
  $`(m, z) \mapsto f(\operatorname{out}(z) + m)`, with {name}`Quotient.out` choosing a
  representative of $`z`, for an injective $`f` in finite dimension with $`f L \subseteq L`.

## Provenance

{forward}`ZLattice.mem_torsionPoints_of_map_mem` is adapted from the private lemma about torsion
points (file [src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean][MultiplicativeNorm]) in
grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here for any injective real linear $`f` with
$`f L \subseteq L` instead of a multiplication $`F(c)` with $`c \ne 0`.

[MultiplicativeNorm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Module

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E) {f : E →ₗ[ℝ] E}

/-- *A singular map has a preimage of infinite index.* If $`\det f = 0` and {lean}`L` is a countable
subgroup, the quotient $`f^{-1} L / (f^{-1} L \cap L)` is infinite: $`f^{-1} L` contains the kernel
of {lean}`f`, a nonzero real vector space, hence is uncountable, while {lean}`L` is countable. When
$`f L \subseteq L`, so that $`L \subseteq f^{-1} L`, this quotient is $`f^{-1} L / L`. (In infinite
dimension $`\det f = 1` by convention.) -/
theorem infinite_quotient_comap_of_det_eq_zero [Countable L] (hdet : LinearMap.det f = 0) :
    Infinite (ZLattice.comap ℝ L f ⧸ L.submoduleOf (ZLattice.comap ℝ L f)) := by
  have : FiniteDimensional ℝ E := by
    by_contra hE
    rw [LinearMap.det_eq_one_of_not_module_finite hE] at hdet
    exact one_ne_zero hdet
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  set N := ZLattice.comap ℝ L f
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  -- `L ∩ N` embeds into the countable group `L`, so `N ≃ (N / (L ∩ N)) × (L ∩ N)` is countable.
  have : Countable (L.submoduleOf N).toAddSubgroup :=
    ((Submodule.inclusion_injective inf_le_right).comp
      (Submodule.submoduleOfEquivInf L N).injective).countable
  -- The quotient module is by definition the quotient group by the underlying subgroup.
  have : Finite (N ⧸ (L.submoduleOf N).toAddSubgroup) := ‹Finite (N ⧸ L.submoduleOf N)›
  have : Countable N := (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
    (s := (L.submoduleOf N).toAddSubgroup)).injective.countable
  -- `t ↦ t • v` embeds `ℝ` into `N`.
  have hmem (t : ℝ) : t • v ∈ N := by
    rw [ZLattice.mem_comap, map_smul, LinearMap.mem_ker.mp hv, smul_zero]
    exact L.zero_mem
  have : Countable ℝ := Function.Injective.countable (f := fun t : ℝ ↦ (⟨t • v, hmem t⟩ : N))
    fun s t h ↦ smul_left_injective ℝ hv0 (congrArg Subtype.val h)
  exact Cardinal.not_countable_real Set.countable_univ

/-- *The index of a lattice in its preimage.* If $`f L \subseteq L` for a full lattice {lean}`L` in
a finite-dimensional real normed space {lean}`E`, then {lean}`L` has index $`|\det f|` in its
preimage $`f^{-1} L`, in the sense of {name}`Nat.card`: when $`\det f = 0` the quotient is infinite
and both sides are $`0`. -/
theorem natCard_quotient_comap_eq_abs_det [FiniteDimensional ℝ E] [DiscreteTopology L]
    [IsZLattice ℝ L] (hf : ∀ l ∈ L, f l ∈ L) :
    (Nat.card (ZLattice.comap ℝ L f ⧸ L.submoduleOf (ZLattice.comap ℝ L f)) : ℝ) =
      |LinearMap.det f| := by
  rcases eq_or_ne (LinearMap.det f) 0 with hdet | hdet
  · have : Countable L := Countable.of_moduleFinite (R := ℤ)
    have := infinite_quotient_comap_of_det_eq_zero L hdet
    rw [hdet, abs_zero, Nat.card_eq_zero_of_infinite, Nat.cast_zero]
  let b := Free.chooseBasis ℤ L
  -- The index of the image is `|det|` of the integer matrix of `f` on a basis of `L`.
  rw [ZLattice.comap, Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective L hf
      (LinearMap.equivOfDetNeZero f hdet).bijective,
    LinearMap.index_range_eq_natAbs_det_toMatrix b b, Nat.cast_natAbs, Int.cast_abs,
    LinearMap.det_toMatrix, ← det_eq_intCast_det_restrict L hf]

/-- *An injective map has a preimage of finite index.* If $`f L \subseteq L` for a finitely
generated $`\mathbb{Z}`-submodule {lean}`L` of a normed {lean}`K`-vector space and an injective
{lean}`K`-linear endomorphism {lean}`f` (with no finite-dimensionality assumption on {lean}`E`),
then $`f^{-1} L / L` is finite: {lean}`f` embeds $`f^{-1} L / L` into $`L / f L`, which is finite in
both zero and positive characteristic. -/
theorem finite_quotient_comap_of_injective (K : Type*) [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [Module.Finite ℤ L]
    {f : E →ₗ[K] E} (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f) :
    Finite (ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) := by
  set M := ZLattice.comap K L f
  set g : L →ₗ[ℤ] L := (f.restrictScalars ℤ).restrict hf
  have hinj_g : Function.Injective g := fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
  have hfin_range : Finite (L ⧸ LinearMap.range g) := by
    obtain ⟨p, hp⟩ := CharP.exists K
    rcases CharP.char_is_prime_or_zero K p with hp_prime | rfl
    · have hpx (x : L) : (p : ℤ) • x = 0 := Subtype.ext <| by
        simp [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero]
      have : Finite L := Module.finite_of_fg_torsion L fun x ↦
        ⟨⟨p, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hp_prime.ne_zero)⟩, hpx x⟩
      exact Quotient.finite _
    · have : CharZero K := CharP.charP_to_charZero K
      have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans_faithfulSMul ℤ K E
      have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
      exact Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hinj_g)
  let fM : M →ₗ[ℤ] L := ((f.restrictScalars ℤ).domRestrict M).codRestrict L
    fun x ↦ (mem_comap K L f).mp x.property
  let φ : M ⧸ L.submoduleOf M →ₗ[ℤ] L ⧸ LinearMap.range g :=
    Submodule.liftQ (L.submoduleOf M) ((LinearMap.range g).mkQ.comp fM) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      -- Both `g` (`restrict`) and `fM` (`codRestrict ∘ domRestrict`) coerce to `f` on `E`.
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, φ] at hq
    obtain ⟨l, hl⟩ := hq
    rw [Submodule.Quotient.mk_eq_zero]
    have hxl : (x : E) = l := hinj (congrArg Subtype.val hl).symm
    simp [Submodule.submoduleOf, hxl]
  exact Finite.of_injective φ hφ_inj

/-- *Injective maps reflect torsion points.* If an injective endomorphism {lean}`f` of a normed
{lean}`K`-vector space maps a finitely generated subgroup {lean}`L` into itself and {lean}`f x` is a
torsion point modulo {lean}`L`, then so is {lean}`x`: $`\#(f^{-1} L / L)` maps $`f^{-1} L` into
{lean}`L`. -/
theorem mem_torsionPoints_of_map_mem (K : Type*) [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [Module.Finite ℤ L]
    {f : E →ₗ[K] E} (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f) {x : E}
    (hx : f x ∈ L.torsionPoints) : x ∈ L.torsionPoints := by
  have := finite_quotient_comap_of_injective K L hf hinj
  obtain ⟨n, hn, hnx⟩ := Submodule.mem_torsionPoints_iff.mp hx
  have hnx' : n • x ∈ ZLattice.comap K L f := (mem_comap K L f).mpr (by rwa [map_nsmul])
  have h0 := card_nsmul_eq_zero' (G := ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f))
    (x := Submodule.Quotient.mk ⟨n • x, hnx'⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  refine Submodule.mem_torsionPoints_iff.mpr ⟨Nat.card (ZLattice.comap K L f ⧸
    L.submoduleOf (ZLattice.comap K L f)) * n, mul_ne_zero Nat.card_pos.ne' hn, ?_⟩
  rw [mul_smul]
  simpa [Submodule.submoduleOf] using h0

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) {f : E →ₗ[ℂ] E}

/-- *The index of a lattice in its preimage, complex case.* If $`f L \subseteq L` for a full lattice
{lean}`L` in a finite-dimensional complex normed space {lean}`E` and a complex linear {lean}`f`,
then {lean}`L` has index $`|\det f|^2`, that is {name}`Complex.normSq` of $`\det f`, in its preimage
$`f^{-1} L`, in the sense of {name}`Nat.card`: both sides are $`0` when $`\det f = 0`. -/
theorem natCard_quotient_comap_eq_normSq_det [DiscreteTopology L] [IsZLattice ℝ L]
    (hf : ∀ l ∈ L, f l ∈ L) :
    (Nat.card (ZLattice.comap ℂ L f ⧸ L.submoduleOf (ZLattice.comap ℂ L f)) : ℝ) =
      Complex.normSq (LinearMap.det f) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [← ZLattice.comap_restrictScalars ℝ,
    natCard_quotient_comap_eq_abs_det L (f := f.restrictScalars ℝ) hf,
    abs_of_nonneg (LinearMap.det_restrictScalars_nonneg f), LinearMap.det_restrictScalars_eq_normSq]

end Complex

section ProdEquiv

variable (K : Type*) [NormedField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [FiniteDimensional K E] (L : Submodule ℤ E) (f : E →ₗ[K] E)

private noncomputable def comapEquiv (hinj : Function.Injective f) :
    ZLattice.comap K L f ≃ L :=
  (LinearEquiv.ofInjectiveEndo f hinj).toEquiv.subtypeEquiv fun _ ↦ by
    rw [LinearEquiv.coe_toEquiv, LinearEquiv.coe_ofInjectiveEndo]
    exact mem_comap K L f

private theorem comapEquiv_apply (hinj : Function.Injective f) (x : ZLattice.comap K L f) :
    (comapEquiv K L f hinj x : E) = f x := by
  rw [comapEquiv, Equiv.subtypeEquiv_apply, Subtype.coe_mk, LinearEquiv.coe_toEquiv,
    LinearEquiv.coe_ofInjectiveEndo]

private noncomputable def cosetEquiv (hf : ∀ l ∈ L, f l ∈ L) :
    L × (ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) ≃ ZLattice.comap K L f where
  toFun p := p.2.out + ⟨p.1, (mem_comap K L f).mpr (hf _ p.1.property)⟩
  invFun x :=
    let q : ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f) :=
      Submodule.Quotient.mk x
    (⟨(x : E) - q.out, by
      have h : x - q.out ∈ L.submoduleOf (ZLattice.comap K L f) :=
        (Submodule.Quotient.eq _).mp (Quotient.out_eq q).symm
      simpa [Submodule.submoduleOf] using h⟩, q)
  left_inv := by
    rintro ⟨m, z⟩
    have hq : Submodule.Quotient.mk (p := L.submoduleOf (ZLattice.comap K L f))
        (z.out + ⟨m, (mem_comap K L f).mpr (hf _ m.property)⟩) = z := by
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out,
        (Submodule.Quotient.mk_eq_zero _).mpr (by simp [Submodule.submoduleOf]), add_zero]
    refine Prod.ext (Subtype.ext ?_) hq
    dsimp only
    rw [hq]
    simp
  right_inv x := Subtype.ext <| by
    simp

/-- *Product decomposition of {lean}`L` along $`f^{-1} L / L`.* For an injective linear endomorphism
{lean}`f` of a finite-dimensional {lean}`K`-vector space {lean}`E` with $`f L \subseteq L`, sending
$`(m, z)` to $`f(\operatorname{out}(z) + m)` (with {name}`Quotient.out` choosing a representative of
$`z`) gives an equivalence $`L \times (f^{-1} L / L) \simeq L`. -/
noncomputable def comapProdEquiv (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f) :
    L × (ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) ≃ L :=
  (cosetEquiv K L f hf).trans (comapEquiv K L f hinj)

/-- Evaluation of {name}`ZLattice.comapProdEquiv`: $`(m, z) \mapsto f(\operatorname{out}(z) + m)`.
-/
@[simp]
theorem comapProdEquiv_apply (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f)
    (m : L) (z : ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) :
    (comapProdEquiv K L f hf hinj (m, z) : E) = f ((z.out : E) + m) := by
  simp [comapProdEquiv, comapEquiv_apply, cosetEquiv]

end ProdEquiv

end ZLattice
