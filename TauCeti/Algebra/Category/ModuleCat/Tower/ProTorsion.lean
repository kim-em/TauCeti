/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\lim` and $`\lim^1` of pro-torsion towers

A tower $`A_0 \leftarrow A_1 \leftarrow \cdots` of modules over a commutative ring $`R` is
_pro-$`r`-torsion_ ({name}`CategoryTheory.Functor.IsProTorsionBy`) if for every $`n` some composite
transition $`A_m \to A_n` is killed by $`r`. This is weaker than $`r` killing every term, and weaker
than the tower being pro-zero, but it is enough for $`r` to kill $`\lim A` and $`\lim^1 A`:
multiplication by $`r` on the tower factors through its image, a pro-zero tower, and pro-zero towers
have vanishing $`\lim` and $`\lim^1`.

Consequently, in a levelwise exact sequence of towers $`K \to A \to B \to C` whose error terms $`K`
and $`C` are pro-$`s`-torsion and pro-$`r`-torsion, the map $`\lim A \to \lim B` has kernel killed
by $`s` and cokernel killed by $`s \cdot r`, and the map $`\lim^1 A \to \lim^1 B` has kernel killed
by $`s \cdot r`. If moreover $`B \to C` is levelwise surjective, that is the sequence is
$`K \to A \to B \to C \to 0`, then the cokernel of $`\lim^1 A \to \lim^1 B` is killed by $`r`. This
is the form in which almost-pro-zero towers
({name (scope := "TauCeti.RingTheory.Almost.ProZero")}`TauCeti.Almost.BasicSetup.IsAlmostProZero`)
are invisible to $`\lim` and $`\lim^1` up to almost zero modules.

## Main declarations

* {forward}`TauCeti.ModuleTower.isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero`: a tower is
  pro-$`r`-torsion iff $`r` kills, for every $`n`, some composite transition
  {name (full := TauCeti.ModuleTower.transitionOfLE)}`transitionOfLE` into $`A_n`.
* {forward}`TauCeti.ModuleTower.isTorsionBy_lim_of_isProTorsionBy`,
  {forward}`TauCeti.ModuleTower.isTorsionBy_limOne_of_isProTorsionBy`: $`r` kills $`\lim A` and
  $`\lim^1 A` for a pro-$`r`-torsion tower $`A`.
* {forward}`TauCeti.ModuleTower.smul_eq_zero_of_limMap_eq_zero`,
  {forward}`TauCeti.ModuleTower.smul_mem_range_limMap`,
  {forward}`TauCeti.ModuleTower.smul_eq_zero_of_limOneMap_eq_zero`: annihilators of the kernel and
  cokernel of $`\lim A \to \lim B` and of the kernel of $`\lim^1 A \to \lim^1 B` in a levelwise
  exact sequence $`K \to A \to B \to C` with pro-torsion error terms.
* {forward}`TauCeti.ModuleTower.smul_mem_range_limOneMap`: the annihilator of the cokernel of
  $`\lim^1 A \to \lim^1 B` in a levelwise exact sequence $`A \to B \to C \to 0` with pro-torsion
  $`C`.

## References

* B. Bhatt, _On the direct summand conjecture and its derived variant_, Invent. Math. 212 (2018),
  §3, Lemma 3.4.
* C. A. Weibel, _An introduction to homological algebra_, §3.5.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite

universe v u

variable {R : Type u} [CommRing R] {F : ModuleTower.{v} R} {r s : R}

/-- A tower of modules is pro-{lean}`r`-torsion exactly when {lean}`r` kills, for every $`n`, some
composite transition $`A_m \to A_n`. -/
theorem isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero :
    F.IsProTorsionBy r ↔ ∀ n, ∃ (m : ℕ) (h : n ≤ m), r • F.transitionOfLE h = 0 := by
  rw [Functor.isProTorsionBy_iff_forall_exists_le]
  simp only [ModuleCat.hom_ext_iff, ModuleCat.hom_smul, ModuleCat.hom_zero, transitionOfLE_def]

/-- *{lean}`r` kills the limit of a pro-{lean}`r`-torsion tower.* -/
theorem isTorsionBy_lim_of_isProTorsionBy (hF : F.IsProTorsionBy r) :
    Module.IsTorsionBy R F.lim r := fun x ↦ by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, h, hm⟩ := isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero.mp hF n
  simpa [F.transitionOfLE_coe_lim x h] using LinearMap.congr_fun hm ((x : F.Product) m)

/-- *{lean}`r` kills the first derived limit of a pro-{lean}`r`-torsion tower.* -/
theorem isTorsionBy_limOne_of_isProTorsionBy (hF : F.IsProTorsionBy r) :
    Module.IsTorsionBy R F.limOne r := fun x ↦ by
  -- The coimage of `r • 𝟙 F` is the cokernel of the inclusion of the `r`-torsion subtower, which
  -- is pro-zero because that inclusion is a pro-isomorphism.
  have hQ : (Abelian.coimage (r • 𝟙 F)).IsProZero :=
    ((Functor.proIsomorphisms_kernel_ι_smul_id_iff r F).mpr hF).2
  have h := LinearMap.congr_fun (limOneMap_comp_eq_zero_of_isProZero
    (Abelian.coimage.π (r • 𝟙 F)) (Abelian.factorThruCoimage (r • 𝟙 F)) hQ) x
  simpa [Abelian.coimage.fac] using h

/-- In a pro-{lean}`r`-torsion tower, {lean}`r` times any family of the product of the terms lies in
the image of the shift map. This is {name}`isTorsionBy_limOne_of_isProTorsionBy` before passing to
the quotient $`\lim^1 A`. -/
theorem smul_mem_range_shift_of_isProTorsionBy (hF : F.IsProTorsionBy r) (x : F.Product) :
    r • x ∈ LinearMap.range F.shift :=
  (Submodule.Quotient.mk_eq_zero _).mp <| by
    rw [Submodule.Quotient.mk_smul]
    exact isTorsionBy_limOne_of_isProTorsionBy hF (x := Submodule.Quotient.mk x)

section Exact

variable {K G C : ModuleTower.{v} R} {i : K ⟶ F} {f : F ⟶ G} {g : G ⟶ C}

/-- In a levelwise exact sequence $`A \to B \to C` with {lean}`C` pro-{lean}`r`-torsion, if the
image in {lean}`C` of a family {lean}`z` of $`B` is compatible, then $`r \cdot z` is the image of a
family of $`A`. -/
theorem exists_productMap_eq_smul_of_isProTorsionBy
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom) (hC : C.IsProTorsionBy r)
    {z : G.Product} (hz : productMap g z ∈ C.lim) : ∃ w, productMap f w = r • z :=
  (exact_productMap hfg _).mp <| by
    simpa using congrArg Subtype.val (isTorsionBy_lim_of_isProTorsionBy hC (x := ⟨_, hz⟩))

/-- In a levelwise exact sequence $`K \to A \to B`, a pro-{lean}`r`-torsion tower {lean}`K` makes
the kernel of $`\lim A \to \lim B` killed by {lean}`r`. -/
theorem smul_eq_zero_of_limMap_eq_zero
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom) (hK : K.IsProTorsionBy r)
    {x : F.lim} (hx : limMap f x = 0) : r • x = 0 := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, h, hm⟩ := isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero.mp hK n
  -- The component of `x` at level `n` comes from `K` at level `m`, whose transition `r` kills.
  obtain ⟨k, hn⟩ := exists_app_transitionOfLE_eq_of_limMap_eq_zero hif hx h
  simpa [hn] using congrArg (i.app (op n)).hom (LinearMap.congr_fun hm k)

/-- In a levelwise exact sequence $`K \to A \to B \to C` with {lean}`K` pro-{lean}`s`-torsion and
{lean}`C` pro-{lean}`r`-torsion, every element of $`\lim B` multiplied by $`s \cdot r` comes from
$`\lim A`. -/
theorem smul_mem_range_limMap
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hK : K.IsProTorsionBy s) (hC : C.IsProTorsionBy r) (y : G.lim) :
    (s * r) • y ∈ LinearMap.range (limMap f) := by
  -- Since `r` kills `lim C`, the family `r • y` lifts levelwise to a family `x` of `A`.
  obtain ⟨x, hx⟩ : ∃ x, productMap f x = r • (y : G.Product) :=
    exists_productMap_eq_smul_of_isProTorsionBy hfg hC
      (coe_limMap_apply g y ▸ (limMap g y).property)
  -- The shift of `x` comes from a family `k` of `K`.
  obtain ⟨k, hk⟩ : ∃ k, productMap i k = F.shift x := (exact_productMap hif _).mp (by
    simp [← shift_natural_apply, hx,
      show G.shift y = 0 from LinearMap.mem_ker.mp (G.lim_eq_ker ▸ y.property)])
  -- Since `s` kills `lim¹ K`, the family `s • k` is a shift, and correcting `s • x` by its
  -- preimage gives a compatible family.
  obtain ⟨κ, hκ⟩ := smul_mem_range_shift_of_isProTorsionBy hK k
  have hmem : s • x - productMap i κ ∈ F.lim := by
    simp [lim_eq_ker, shift_natural_apply, hκ, hk]
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [coe_limMap_apply, hx, smul_smul, (exact_productMap hif).apply_apply_eq_zero]

/-- In a levelwise exact sequence $`K \to A \to B \to C` with {lean}`K` pro-{lean}`s`-torsion and
{lean}`C` pro-{lean}`r`-torsion, the kernel of $`\lim^1 A \to \lim^1 B` is killed by $`s \cdot r`.
-/
theorem smul_eq_zero_of_limOneMap_eq_zero
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hK : K.IsProTorsionBy s) (hC : C.IsProTorsionBy r) {x : F.limOne}
    (hx : limOneMap f x = 0) : (s * r) • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [limOneMap_mk, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨z, hz⟩ := hx
  -- The image of `z` in `C` is a compatible family, so `r` kills it and `r • z` lifts to `A`.
  have hgz : productMap g z ∈ C.lim := by
    simp [lim_eq_ker, shift_natural_apply, hz, (exact_productMap hfg).apply_apply_eq_zero]
  obtain ⟨w, hw⟩ := exists_productMap_eq_smul_of_isProTorsionBy hfg hC hgz
  -- Then `r • x - shift w` comes from a family `k` of `K`, and `s • k` is a shift.
  obtain ⟨k, hk⟩ : ∃ k, productMap i k = r • x - F.shift w := (exact_productMap hif _).mp (by
    simp [← shift_natural_apply, hw, hz])
  obtain ⟨κ, hκ⟩ := smul_mem_range_shift_of_isProTorsionBy hK k
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨s • w + productMap i κ, ?_⟩
  simp [shift_natural_apply, hκ, hk, smul_sub, smul_smul]

/-- In a levelwise exact sequence $`A \to B \to C \to 0` with {lean}`C` pro-{lean}`r`-torsion, every
element of $`\lim^1 B` multiplied by {lean}`r` comes from $`\lim^1 A`. -/
theorem smul_mem_range_limOneMap
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) (hC : C.IsProTorsionBy r)
    (y : G.limOne) : r • y ∈ LinearMap.range (limOneMap f) :=
  (exact_limOneMap hfg hg _).mp (by
    rw [map_smul, isTorsionBy_limOne_of_isProTorsionBy hC])

end Exact

end TauCeti.ModuleTower
