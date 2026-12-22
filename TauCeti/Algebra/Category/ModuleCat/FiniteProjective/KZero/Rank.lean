/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
public import TauCeti.LinearAlgebra.InvariantBasisNumber
public import TauCeti.RingTheory.LocalRing.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K_0` of rings whose projective modules are stably free

For a ring $`A`, not necessarily commutative, the class $`[A]` of the regular module
({name}`TauCeti.finiteProjectiveModulesRegular` applied to $`A`) generates a copy of $`\mathbb{Z}`
in the split Grothendieck group of finitely generated projective $`A`-modules as soon as $`A` has
the invariant basis number property: $`n[A] = m[A]` forces $`A^{n+k} \simeq A^{m+k}` for some $`k`,
hence $`n = m`. If moreover every finitely generated projective $`A`-module is stably free, every
class is a multiple of $`[A]`, so this group is $`\mathbb{Z}`, with $`[A] \mapsto 1`. Over a ring
with the strong rank condition the isomorphism sends the class of a free module to its rank.

Both hypotheses are also necessary for $`n \mapsto n[A]` to be an isomorphism. If it is injective,
then $`A^n \simeq A^m` forces $`n = m`, as it gives $`n[A] = m[A]`. The class of a module $`P` is a
multiple of $`[A]` only when $`P` is stably free, since $`[P] = a[A] - b[A]` makes $`P \times A^b`
stably equivalent to $`A^a`. In general every class is $`[P] - n[A]`: adding a complement $`N` of
$`Q`, with $`Q \times N \simeq A^n`, turns $`[P] - [Q]` into $`[P \times N] - n[A]`.

Following the right-module convention of algebraic $`K`-theory, $`K_0(R)` is the split Grothendieck
group of finitely generated projective right $`R`-modules, encoded as left $`R^{mop}`-modules:
{name}`TauCeti.FiniteProjectiveRight` applied to $`R` and {name}`TauCeti.KZero` applied to $`R`,
defined in {module}`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs`. The criterion
applies to division rings, where every module is free, to possibly noncommutative local rings and to
commutative principal ideal domains such as $`\mathbb{Z}`, where every finitely generated projective
module is free; for these $`K_0(R) \cong \mathbb{Z}`. Over the zero ring every module is zero and
$`K_0` is trivial.

## Main definitions

* {forward}`TauCeti.FiniteProjectiveModules.freeProjective` applied to $`A` and $`n`: the finite
  free module $`A^n` as a finitely generated projective $`A`-module, with class $`n[A]`
  ({forward}`TauCeti.FiniteProjectiveModules.of_freeProjective`).
* {forward}`TauCeti.FiniteProjectiveModules.rankEquiv` applied to $`A` and a hypothesis $`h`: the
  isomorphism of the split $`K_0` of finitely generated projective $`A`-modules with $`\mathbb{Z}`,
  when $`A` has invariant basis number and every such module is stably free.

## Main results

* {forward}`TauCeti.FiniteProjectiveModules.zsmul_of_finiteProjectiveModulesRegular_injective`: with
  invariant basis number, $`n \mapsto n[A]` is injective, and
  {forward}`TauCeti.FiniteProjectiveModules.zsmul_of_finiteProjectiveModulesRegular_injective_iff`:
  it is injective exactly when $`A` has invariant basis number.
* {forward}`TauCeti.FiniteProjectiveModules.exists_zsmul_eq_of_isStablyFree`: the class of a stably
  free module is a multiple of $`[A]`, and
  {forward}`TauCeti.FiniteProjectiveModules.exists_zsmul_eq_iff_isStablyFree`: only the classes of
  stably free modules are.
* {forward}`TauCeti.FiniteProjectiveModules.exists_zsmul_of_finiteProjectiveModulesRegular_eq`: when
  every finitely generated projective module is stably free, every class is a multiple of $`[A]`,
  and
  {forward}`TauCeti.FiniteProjectiveModules.zsmul_of_finiteProjectiveModulesRegular_surjective_iff`:
  only then.
* {forward}`TauCeti.FiniteProjectiveModules.zsmul_of_finiteProjectiveModulesRegular_bijective_iff`:
  $`n \mapsto n[A]` is bijective exactly when $`A` has invariant basis number and every finitely
  generated projective module is stably free.
* {forward}`TauCeti.FiniteProjectiveModules.exists_of_sub_nsmul_of_finiteProjectiveModulesRegular_eq`:
  every class is $`[P] - n[A]`.
* {forward}`TauCeti.FiniteProjectiveModules.rankEquiv_of`: the class of a free module goes to its
  rank.
* {forward}`TauCeti.FiniteProjectiveModules.subsingleton_splitK0`: $`K_0` of the zero ring is
  trivial.
* {forward}`TauCeti.FiniteProjectiveModules.isAddTorsionFree_splitK0`: the split $`K_0` of finitely
  generated projective modules over a possibly noncommutative local ring is torsion-free.
* {forward}`TauCeti.kZero_divisionRing`: $`K_0` of a division ring is $`\mathbb{Z}`, with
  $`[D] \mapsto 1`.
* {forward}`TauCeti.kZero_of_isLocalRing`: $`K_0` of a possibly noncommutative local ring is
  $`\mathbb{Z}`, with $`[R] \mapsto 1`.
* {forward}`TauCeti.kZero_of_isPrincipalIdealRing`: $`K_0` of a commutative principal ideal domain
  is $`\mathbb{Z}`, with $`[R] \mapsto 1`, and {forward}`TauCeti.kZero_int` the case of
  $`\mathbb{Z}`.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §2, the
  examples of division rings and principal ideal domains at the start of the section, p. 5,
  Lemma 2.1, for the normal form $`[P] - n[A]`, and Chapter I, Lemma 2.2 (finitely generated
  projective modules over a local ring are free).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits _root_.Module

universe u

namespace FiniteProjectiveModules

variable (A : Type u) [Ring A]

/-- The finite free module $`A^n`, including $`A^0 = 0`, as a finitely generated projective
{lean}`A`-module. -/
abbrev freeProjective (n : ℕ) : (finiteProjectiveModules A).FullSubcategory :=
  of A (Fin n → A)

/-- The class of $`A^n` is $`n[A]`. -/
@[simp]
theorem of_freeProjective (n : ℕ) :
    SplitK0.of.{u} (freeProjective A n) = n • SplitK0.of.{u} (finiteProjectiveModulesRegular A) :=
  SplitK0.of_eq_nsmul_of_linearEquiv_fin (.refl _ _) (.refl _ _)

/-- *Invariant basis number in $`K_0`.* If {lean}`A` has the invariant basis number property, then
the multiples $`n[A]`, $`n : \mathbb{Z}`, of the class of the regular module are pairwise distinct.
-/
theorem zsmul_of_finiteProjectiveModulesRegular_injective [InvariantBasisNumber A] :
    Function.Injective fun z : ℤ ↦ z • SplitK0.of.{u} (finiteProjectiveModulesRegular A) := by
  refine (injective_iff_map_eq_zero
    (zmultiplesHom _ (SplitK0.of.{u} (finiteProjectiveModulesRegular A)))).2 fun z hz ↦ ?_
  -- Write `z = n - m` with `n m : ℕ`, so that `n[A] = m[A]`, that is `[Aⁿ] = [Aᵐ]`.
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, z = n - m := ⟨z.toNat, (-z).toNat, by omega⟩
  rw [zmultiplesHom_apply, sub_smul, sub_eq_zero, natCast_zsmul, natCast_zsmul,
    ← of_freeProjective A n, ← of_freeProjective A m, SplitK0.of_eq_of_iff_stableEquivalent,
    stableEquivalent_iff] at hz
  obtain ⟨k, ⟨e⟩⟩ := hz
  have := eq_of_fin_equiv A <| (LinearEquiv.piFinAppend A A n k).trans <|
    e.trans (LinearEquiv.piFinAppend A A m k).symm
  omega

/-- The class of a stably free finitely generated projective {lean}`A`-module is an integer multiple
of $`[A]`. -/
theorem exists_zsmul_eq_of_isStablyFree
    (P : (finiteProjectiveModules A).FullSubcategory) [IsStablyFree A P.obj] :
    ∃ z : ℤ, z • SplitK0.of.{u} (finiteProjectiveModulesRegular A) = SplitK0.of.{u} P := by
  -- `P × N` is finite free for a finite free `N`, so `[P] = [P × N] - [N]` is a multiple of `[A]`.
  obtain ⟨N, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod A P.obj
  let eP := ((Module.Free.chooseBasis A (P.obj × N)).reindex (Fintype.equivFin _)).equivFun
  let eN := ((Module.Free.chooseBasis A N).reindex (Fintype.equivFin _)).equivFun
  have hPN : SplitK0.of.{u} (of A (P.obj × N)) = SplitK0.of.{u} P + SplitK0.of.{u} (of A N) :=
    SplitK0.of_eq_add_of_linearEquiv_prod (.refl _ _)
  refine ⟨(Fintype.card (Module.Free.ChooseBasisIndex A (P.obj × N)) : ℤ) -
    Fintype.card (Module.Free.ChooseBasisIndex A N), ?_⟩
  rw [sub_smul, natCast_zsmul, natCast_zsmul,
    ← SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := of A (P.obj × N)) eP (.refl _ _),
    ← SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := of A N) eN (.refl _ _), hPN,
    add_sub_cancel_right]

/-- If every finitely generated projective {lean}`A`-module is stably free, every class in the split
$`K_0` of finitely generated projective {lean}`A`-modules is an integer multiple of $`[A]`. -/
theorem exists_zsmul_of_finiteProjectiveModulesRegular_eq
    (h : ∀ P : (finiteProjectiveModules A).FullSubcategory, IsStablyFree A P.obj)
    (x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) :
    ∃ z : ℤ, z • SplitK0.of.{u} (finiteProjectiveModulesRegular A) = x :=
  SplitK0.surjective_of_forall_of_mem_range
    (f := zmultiplesHom (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory)
      (SplitK0.of.{u} (finiteProjectiveModulesRegular A)))
    (fun P ↦ have := h P
      let ⟨z, hz⟩ := exists_zsmul_eq_of_isStablyFree A P
      AddMonoidHom.mem_range.2 ⟨z, by rw [zmultiplesHom_apply, hz]⟩) x

/-- *The free-class map and invariant basis number.* The map $`n \mapsto n[A]` from $`\mathbb{Z}` to
the split $`K_0` of finitely generated projective {lean}`A`-modules is injective exactly when
{lean}`A` has the invariant basis number property. -/
theorem zsmul_of_finiteProjectiveModulesRegular_injective_iff :
    (Function.Injective fun z : ℤ ↦ z • SplitK0.of.{u} (finiteProjectiveModulesRegular A)) ↔
      InvariantBasisNumber A := by
  refine ⟨fun h ↦ ⟨fun {n m} e ↦ ?_⟩, fun _ ↦ zsmul_of_finiteProjectiveModulesRegular_injective A⟩
  -- `Aⁿ ≃ Aᵐ` gives `n[A] = [Aⁿ] = m[A]`.
  have hnm : (n : ℤ) • SplitK0.of.{u} (finiteProjectiveModulesRegular A) =
      (m : ℤ) • SplitK0.of.{u} (finiteProjectiveModulesRegular A) := by
    rw [natCast_zsmul, natCast_zsmul, ← of_freeProjective A n]
    exact SplitK0.of_eq_nsmul_of_linearEquiv_fin e (.refl _ _)
  exact_mod_cast h hnm

/-- *Stably free classes.* The class of a finitely generated projective {lean}`A`-module {lean}`P`
is an integer multiple of $`[A]` exactly when {lean}`P` is stably free. -/
theorem exists_zsmul_eq_iff_isStablyFree (P : (finiteProjectiveModules A).FullSubcategory) :
    (∃ z : ℤ, z • SplitK0.of.{u} (finiteProjectiveModulesRegular A) = SplitK0.of.{u} P) ↔
      IsStablyFree A P.obj := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun _ ↦ exists_zsmul_eq_of_isStablyFree A P⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, z = a - b := ⟨z.toNat, (-z).toNat, by omega⟩
  -- `[P] = a[A] - b[A]` says that `P × Aᵇ` and `Aᵃ` have the same class.
  have h : SplitK0.of.{u} (P ⊞ freeProjective A b) = SplitK0.of.{u} (freeProjective A a) := by
    rw [SplitK0.of_biprod, of_freeProjective, of_freeProjective, ← hz, sub_smul, natCast_zsmul,
      natCast_zsmul, sub_add_cancel]
  obtain ⟨k, ⟨e⟩⟩ := (SplitK0.of_eq_of_iff_exists_prod_linearEquiv_fin (.refl _ _)).1 h
  -- So `P × (Aᵇ × Aᵏ) ≃ Aᵃ⁺ᵏ` is free.
  have : Module.Free A (P.obj × ((Fin b → A) × (Fin k → A))) :=
    .of_equiv ((LinearEquiv.prodAssoc A P.obj _ _).symm.trans
      (((biprodLinearEquiv P (freeProjective A b)).symm.prodCongr (.refl A _)).trans e)).symm
  exact IsStablyFree.of_free_prod A P.obj ((Fin b → A) × (Fin k → A))

/-- *The free-class map and stably free modules.* The map $`n \mapsto n[A]` from $`\mathbb{Z}` to
the split $`K_0` of finitely generated projective {lean}`A`-modules is surjective exactly when every
finitely generated projective {lean}`A`-module is stably free. -/
theorem zsmul_of_finiteProjectiveModulesRegular_surjective_iff :
    (Function.Surjective fun z : ℤ ↦ z • SplitK0.of.{u} (finiteProjectiveModulesRegular A)) ↔
      ∀ P : (finiteProjectiveModules A).FullSubcategory, IsStablyFree A P.obj :=
  ⟨fun h P ↦ (exists_zsmul_eq_iff_isStablyFree A P).1 (h _),
    exists_zsmul_of_finiteProjectiveModulesRegular_eq A⟩

/-- The map $`n \mapsto n[A]` from $`\mathbb{Z}` to the split $`K_0` of finitely generated
projective {lean}`A`-modules is bijective exactly when {lean}`A` has the invariant basis number
property and every finitely generated projective {lean}`A`-module is stably free. -/
theorem zsmul_of_finiteProjectiveModulesRegular_bijective_iff :
    (Function.Bijective fun z : ℤ ↦ z • SplitK0.of.{u} (finiteProjectiveModulesRegular A)) ↔
      InvariantBasisNumber A ∧
        ∀ P : (finiteProjectiveModules A).FullSubcategory, IsStablyFree A P.obj :=
  and_congr (zsmul_of_finiteProjectiveModulesRegular_injective_iff A)
    (zsmul_of_finiteProjectiveModulesRegular_surjective_iff A)

/-- *Normal form in projective $`K_0`.* Every class in the split $`K_0` of finitely generated
projective {lean}`A`-modules is $`[P] - n[A]` for a finitely generated projective {lean}`A`-module
$`P` and a natural number $`n`. -/
theorem exists_of_sub_nsmul_of_finiteProjectiveModulesRegular_eq
    (x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) :
    ∃ (P : (finiteProjectiveModules A).FullSubcategory) (n : ℕ),
      SplitK0.of.{u} P - n • SplitK0.of.{u} (finiteProjectiveModulesRegular A) = x := by
  obtain ⟨X, Y, rfl⟩ := SplitK0.exists_eq_sub x
  -- Add a complement `N` of `Y`, with `Y × N ≃ Aⁿ`, to both terms.
  obtain ⟨N, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin A Y.obj
  refine ⟨X ⊞ of A N, n, ?_⟩
  rw [SplitK0.of_biprod, ← SplitK0.of_eq_nsmul_of_linearEquiv_fin
    (R' := finiteProjectiveModulesRegular A) ((biprodLinearEquiv Y (of A N)).trans e) (.refl _ _),
    SplitK0.of_biprod]
  abel

variable [InvariantBasisNumber A]
  (h : ∀ P : (finiteProjectiveModules A).FullSubcategory, IsStablyFree A P.obj)

/-- *$`K_0` is $`\mathbb{Z}` when projective modules are stably free.* If {lean}`A` has invariant
basis number and every finitely generated projective {lean}`A`-module is stably free, then the split
$`K_0` of finitely generated projective {lean}`A`-modules is $`\mathbb{Z}`, with inverse
$`n \mapsto n[A]`. -/
noncomputable def rankEquiv : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+ ℤ :=
  (AddEquiv.ofBijective (zmultiplesHom _ (SplitK0.of.{u} (finiteProjectiveModulesRegular A)))
    ⟨zsmul_of_finiteProjectiveModulesRegular_injective A,
      fun x ↦ exists_zsmul_of_finiteProjectiveModulesRegular_eq A h x⟩).symm

@[simp]
theorem rankEquiv_symm_apply (z : ℤ) :
    (rankEquiv A h).symm z = z • SplitK0.of.{u} (finiteProjectiveModulesRegular A) :=
  (rfl)

theorem rankEquiv_zsmul_of_finiteProjectiveModulesRegular (z : ℤ) :
    rankEquiv A h (z • SplitK0.of.{u} (finiteProjectiveModulesRegular A)) = z :=
  (rankEquiv A h).apply_symm_apply z

@[simp]
theorem rankEquiv_of_finiteProjectiveModulesRegular :
    rankEquiv A h (SplitK0.of.{u} (finiteProjectiveModulesRegular A)) = 1 := by
  simpa using rankEquiv_zsmul_of_finiteProjectiveModulesRegular A h 1

/-- Over a ring with the strong rank condition, {name}`TauCeti.FiniteProjectiveModules.rankEquiv`
sends the class of a free module to its rank. -/
@[simp]
theorem rankEquiv_of [StrongRankCondition A] (P : (finiteProjectiveModules A).FullSubcategory)
    [Module.Free A P.obj] : rankEquiv A h (SplitK0.of.{u} P) = finrank A P.obj := by
  rw [SplitK0.of_eq_nsmul_of_linearEquiv_fin (R' := finiteProjectiveModulesRegular A)
    (Module.finBasis A P.obj).equivFun (.refl _ _), ← natCast_zsmul,
    rankEquiv_zsmul_of_finiteProjectiveModulesRegular]

end FiniteProjectiveModules

/-- Over the zero ring every module is zero, so the split $`K_0` of finitely generated projective
modules is trivial. -/
instance FiniteProjectiveModules.subsingleton_splitK0 (A : Type u) [Ring A] [Subsingleton A] :
    Subsingleton (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices ∀ x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory, x = 0 by
    rw [this x, this y]
  intro x
  induction x using SplitK0.induction_on with
  | zero => rfl
  | of P =>
    have : Subsingleton ((finiteProjectiveModules A).ι.obj P) := Module.subsingleton A P.obj
    exact SplitK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
      (finiteProjectiveModules A).ι P (ModuleCat.isZero_of_subsingleton _))
  | neg x hx => rw [hx, neg_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Over a possibly noncommutative local ring every finitely generated projective module is free,
so the split $`K_0` of finitely generated projective modules is $`\mathbb{Z}`
({name}`TauCeti.FiniteProjectiveModules.rankEquiv`) and in particular torsion-free. -/
instance FiniteProjectiveModules.isAddTorsionFree_splitK0 (B : Type u) [Ring B]
    [IsLocalRing B] :
    IsAddTorsionFree (SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :=
  let e := rankEquiv B fun P ↦
    have := Module.free_of_projective_of_isLocalRing (R := B) (M := P.obj)
    inferInstance
  e.injective.isAddTorsionFree e.toAddMonoidHom

/-- $`K_0` of a division ring {lean}`D` is $`\mathbb{Z}`, with the class of the free right module of
rank one going to $`1`. -/
theorem kZero_divisionRing (D : Type u) [DivisionRing D] :
    ∃ e : KZero D ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular Dᵐᵒᵖ)) = 1 :=
  ⟨FiniteProjectiveModules.rankEquiv Dᵐᵒᵖ fun _ ↦ inferInstance,
    FiniteProjectiveModules.rankEquiv_of_finiteProjectiveModulesRegular _ _⟩

/-- $`K_0` of a possibly noncommutative local ring {lean}`R` is $`\mathbb{Z}`, with the class of the
free right module of rank one going to $`1`: every finitely generated projective module is free, and
a local ring has invariant basis number. -/
theorem kZero_of_isLocalRing (R : Type u) [Ring R] [IsLocalRing R] :
    ∃ e : KZero R ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular Rᵐᵒᵖ)) = 1 :=
  ⟨FiniteProjectiveModules.rankEquiv Rᵐᵒᵖ fun P ↦
      have := Module.free_of_projective_of_isLocalRing (R := Rᵐᵒᵖ) (M := P.obj)
      inferInstance,
    FiniteProjectiveModules.rankEquiv_of_finiteProjectiveModulesRegular _ _⟩

/-- $`K_0` of a commutative principal ideal domain {lean}`R` is $`\mathbb{Z}`, with the class of the
free right module of rank one going to $`1`: every finitely generated projective module is free. -/
theorem kZero_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∃ e : KZero R ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular Rᵐᵒᵖ)) = 1 := by
  have : IsPrincipalIdealRing Rᵐᵒᵖ :=
    .of_surjective (RingEquiv.toOpposite R) (RingEquiv.toOpposite R).surjective
  exact ⟨FiniteProjectiveModules.rankEquiv Rᵐᵒᵖ fun _ ↦ inferInstance,
    FiniteProjectiveModules.rankEquiv_of_finiteProjectiveModulesRegular _ _⟩

/-- $`K_0(\mathbb{Z})` is $`\mathbb{Z}`, with the class of the free module of rank one going to
$`1`. -/
theorem kZero_int :
    ∃ e : KZero ℤ ≃+ ℤ, e (SplitK0.of (finiteProjectiveModulesRegular ℤᵐᵒᵖ)) = 1 :=
  kZero_of_isPrincipalIdealRing ℤ

end TauCeti
