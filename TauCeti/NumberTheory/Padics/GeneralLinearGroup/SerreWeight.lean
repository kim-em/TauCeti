/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Unitriangular
import TauCeti.RingTheory.MvPolynomial.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre weights of $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})`

Let $`\mathcal{l}` be a prime and $`k` a field of characteristic $`\mathcal{l}`. For
$`n : \mathbb{N}` and $`m : \mathbb{Z}`, the Serre weight
$`\sigma_{n,m} = \operatorname{Sym}^n k^2 \otimes \det^m` is the representation of
$`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})` on the binary forms of degree $`n` over $`k`
obtained by reducing modulo $`\mathcal{l}`: a matrix $`g` acts through its image $`r(g)` in
$`\operatorname{GL}_2(\mathbb{F}_{\mathcal{l}}) \subseteq \operatorname{GL}_2(k)`, by the
substitution of standard vectors {name}`TauCeti.polynomialAction` twisted by $`\det(r(g))^m`
({forward}`TauCeti.serreWeight`). The forms of degree $`n` are $`\operatorname{Sym}^n k^2` with its
induced action
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial")}`TauCeti.symPowerRepEquivPolynomialRep`),
and they have dimension $`n + 1` ({name}`TauCeti.finrank_homogeneousSubmodule_fin_two`); in
particular $`\sigma_{0,m}` is the character $`\det^m` and $`\sigma_{\mathcal{l}-1,0}` has dimension
$`\mathcal{l}`.

For $`0 \le n \le \mathcal{l} - 1` and $`m` modulo $`\mathcal{l} - 1`, the
$`\mathcal{l} (\mathcal{l} - 1)` representations $`\sigma_{n,m}` are the irreducible smooth
representations of $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})` over an algebraic closure of
$`\mathbb{F}_{\mathcal{l}}` (BCDT, §1.3). They are the weights from which the mod $`\mathcal{l}`
representations of $`\operatorname{GL}_2(\mathbb{Q}_{\mathcal{l}})` are compactly induced. This file
constructs them and proves:

* they factor through $`\operatorname{GL}_2(\mathbb{F}_{\mathcal{l}})`: the first congruence
  subgroup, the kernel of reduction modulo $`\mathcal{l}`, acts trivially
  ({forward}`TauCeti.serreWeight_apply_eq_one`);
* $`\sigma_{n,m}` only depends on $`m` modulo $`\mathcal{l} - 1`, because $`\det(r(g))` lies in
  $`\mathbb{F}_{\mathcal{l}}^\times` ({forward}`TauCeti.serreWeight_eq_of_modEq`);
* $`\sigma_{n,m}` is absolutely irreducible for $`n < \mathcal{l}`: it is irreducible over every
  field of characteristic $`\mathcal{l}` ({forward}`TauCeti.isIrreducible_serreWeight`), because
  $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})` acts irreducibly on $`\operatorname{Sym}^n k^2`
  through $`\operatorname{GL}_2(k)` ({name}`TauCeti.isIrreducible_polynomialRep_comp_map`);
* for $`n, n' < \mathcal{l}`, $`\sigma_{n,m} \cong \sigma_{n',m'}` exactly when $`n = n'` and
  {forward_lean}`m ≡ m' [ZMOD ℓ - 1]` ({forward}`TauCeti.nonempty_equiv_serreWeight_iff`), so the
  $`\mathcal{l} (\mathcal{l} - 1)` weights are pairwise non-isomorphic.

That every irreducible smooth representation is some $`\sigma_{n,m}` is not proved here.

## Main definitions

* {forward}`TauCeti.serreWeight`, applied to $`\mathcal{l}`, $`k`, $`n` and $`m`: the Serre weight
  $`\sigma_{n,m} = \operatorname{Sym}^n k^2 \otimes \det^m` of
  $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})`.

## Main results

* {forward}`TauCeti.serreWeight_def`: $`\sigma_{n,m}` is the twist by $`\det^m` of the binary forms
  of degree $`n`.
* {forward}`TauCeti.coe_serreWeight_apply`: $`g` acts by $`\det(r(g))^m` times the substitution of
  standard vectors by $`r(g)`.
* {forward}`TauCeti.serreWeight_apply_eq_one`: the kernel of reduction modulo $`\mathcal{l}` acts
  trivially.
* {forward}`TauCeti.serreWeight_eq_of_modEq`: $`\sigma_{n,m} = \sigma_{n,m'}` when
  {forward_lean}`m ≡ m' [ZMOD ℓ - 1]`.
* {forward}`TauCeti.isIrreducible_serreWeight`: $`\sigma_{n,m}` is irreducible for
  $`n < \mathcal{l}`.
* {forward}`TauCeti.nonempty_equiv_serreWeight_iff`: for $`n < \mathcal{l}`,
  $`\sigma_{n,m} \cong \sigma_{n',m'}` if and only if $`n = n'` and
  {forward_lean}`m ≡ m' [ZMOD ℓ - 1]`.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over
  $`\mathbb{Q}`: wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854: the
  irreducible representations $`\sigma_{n,m}` of $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})`.
-/

public section

open MvPolynomial Matrix

namespace TauCeti

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [CharP k ℓ]

/-- *The Serre weight $`\sigma_{n,m} = \operatorname{Sym}^n k^2 \otimes \det^m` of
$`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})`*, for a field {lean}`k` of characteristic
{lean}`ℓ`. A matrix $`g` acts on the binary forms of degree {lean}`n` over {lean}`k` through its
reduction $`r(g)` modulo {lean}`ℓ`, by $`\det(r(g))^m` times the substitution of standard vectors by
$`r(g)`. -/
noncomputable def serreWeight (n : ℕ) (m : ℤ) :
    Representation k (GL (Fin 2) ℤ_[ℓ]) (homogeneousSubmodule (Fin 2) k n) :=
  Representation.charTwist
    ((GeneralLinearGroup.det ^ m).comp ((GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)).comp
      (GeneralLinearGroup.map PadicInt.toZMod)))
    ((polynomialRep (Fin 2) k n).comp ((GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)).comp
      (GeneralLinearGroup.map PadicInt.toZMod)))

/-- The defining equation of {name}`TauCeti.serreWeight`: it is the twist of the binary forms of
degree {lean}`n`, on which $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})` acts through reduction
modulo {lean}`ℓ`, by the character $`\det^m` of the reduction. This is how the general theory of
{name}`Representation.charTwist` applies to it. -/
theorem serreWeight_def (n : ℕ) (m : ℤ) :
    serreWeight ℓ k n m = Representation.charTwist
      ((GeneralLinearGroup.det ^ m).comp ((GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)).comp
        (GeneralLinearGroup.map PadicInt.toZMod)))
      ((polynomialRep (Fin 2) k n).comp ((GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)).comp
        (GeneralLinearGroup.map PadicInt.toZMod))) :=
  (rfl)

variable {ℓ k}

/-- *The action of $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})` on a Serre weight*: with
$`r(g) \in \operatorname{GL}_2(k)` the reduction of {lean}`g` modulo {lean}`ℓ`, {lean}`g` sends a
form $`f(x, y)` of degree {lean}`n` to
$`\det(r(g))^m f(r(g)_{00} x + r(g)_{10} y, r(g)_{01} x + r(g)_{11} y)`. -/
@[simp]
theorem coe_serreWeight_apply {n : ℕ} {m : ℤ} (g : GL (Fin 2) ℤ_[ℓ])
    (f : homogeneousSubmodule (Fin 2) k n) :
    (serreWeight ℓ k n m g f : MvPolynomial (Fin 2) k) =
      ((GeneralLinearGroup.det (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
          (GeneralLinearGroup.map PadicInt.toZMod g)) ^ m : kˣ) : k) •
        polynomialAction (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
          (GeneralLinearGroup.map PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k) f := by
  simp [serreWeight_def]

/-- *Serre weights factor through $`\operatorname{GL}_2(\mathbb{F}_{\mathcal{l}})`*: a matrix
congruent to the identity modulo {lean}`ℓ` acts trivially. -/
theorem serreWeight_apply_eq_one {n : ℕ} {m : ℤ} {g : GL (Fin 2) ℤ_[ℓ]}
    (hg : GeneralLinearGroup.map PadicInt.toZMod g = 1) : serreWeight ℓ k n m g = 1 := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  simp [hg]

/-- *A Serre weight only depends on the determinant exponent modulo $`\mathcal{l} - 1`*: the
reduction of $`\det g` lies in $`\mathbb{F}_{\mathcal{l}}^\times`, whose elements have order
dividing $`\mathcal{l} - 1`. -/
theorem serreWeight_eq_of_modEq {n : ℕ} {m m' : ℤ} (h : m ≡ m' [ZMOD (ℓ - 1 : ℕ)]) :
    serreWeight ℓ k n m = serreWeight ℓ k n m' := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun f ↦ Subtype.ext ?_
  rw [coe_serreWeight_apply, coe_serreWeight_apply, GeneralLinearGroup.map_det]
  congr 2
  -- The determinant of the reduction of `g` is a unit of `𝔽_ℓ`, so its powers are periodic.
  have hu : Units.map (ZMod.castHom dvd_rfl k : ZMod ℓ →* k)
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g)) ^ (ℓ - 1) = 1 := by
    rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]
  rw [zpow_eq_zpow_emod' m hu, zpow_eq_zpow_emod' m' hu, h.eq]

/-- *Serre weights are irreducible*: for $`n < \mathcal{l}`, the Serre weight $`\sigma_{n,m}` is an
irreducible representation of $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})` over every field
{lean}`k` of characteristic {lean}`ℓ`. -/
theorem isIrreducible_serreWeight {n : ℕ} (hn : n < ℓ) (m : ℤ) :
    (serreWeight ℓ k n m).IsIrreducible := by
  rw [serreWeight_def, Representation.isIrreducible_charTwist_iff,
    ← GeneralLinearGroup.map_comp]
  exact isIrreducible_polynomialRep_comp_map _
    ((IsUnit.natCast_factorial_iff_of_charP ℓ).mpr hn).ne_zero

/-- A matrix reducing to an upper unitriangular matrix acts on a Serre weight by the substitution
of standard vectors alone: its determinant twist is trivial. -/
private theorem coe_serreWeight_apply_of_map_eq_transvection {n : ℕ} {m : ℤ}
    {g : GL (Fin 2) ℤ_[ℓ]} {t : k}
    (hg : (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k) (GeneralLinearGroup.map PadicInt.toZMod
      g) : Matrix (Fin 2) (Fin 2) k) = transvection 0 1 t) (f : homogeneousSubmodule (Fin 2) k n) :
    (serreWeight ℓ k n m g f : MvPolynomial (Fin 2) k) =
      polynomialAction (transvection (0 : Fin 2) 1 t) f := by
  have hdet : GeneralLinearGroup.det (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
      (GeneralLinearGroup.map PadicInt.toZMod g)) = 1 := Units.ext <| by
    rw [GeneralLinearGroup.val_det_apply, hg, det_transvection_of_ne _ _ (by decide), Units.val_one]
  rw [coe_serreWeight_apply, hdet, _root_.one_zpow, Units.val_one, one_smul, hg]

/-- A matrix reducing to $`\operatorname{diag}(u, 1)` scales a multiple of $`x^n` in the Serre
weight $`\sigma_{n,m}` by $`u^m u^n`. -/
private theorem coe_serreWeight_apply_of_map_eq_diagonal {n : ℕ} {m : ℤ} {g : GL (Fin 2) ℤ_[ℓ]}
    {u : kˣ} (hg : (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k) (GeneralLinearGroup.map
      PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k) = diagonal ![(u : k), 1])
    {f : homogeneousSubmodule (Fin 2) k n} {c : k}
    (hf : (f : MvPolynomial (Fin 2) k) = c • X 0 ^ n) :
    serreWeight ℓ k n m g f = (((u ^ m : kˣ) : k) * (u : k) ^ n) • f := by
  refine Subtype.ext ?_
  have hdet : GeneralLinearGroup.det (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
      (GeneralLinearGroup.map PadicInt.toZMod g)) = u := Units.ext <| by
    simp [GeneralLinearGroup.val_det_apply, hg]
  have hx := polynomialAction_diagonal_polynomialMonomial k n 0 ![(u : k), 1]
  rw [polynomialMonomial_zero_right] at hx
  rw [coe_serreWeight_apply, hdet, hg, Submodule.coe_smul, hf, map_smul, hx]
  simp [smul_smul, mul_comm, mul_left_comm]

/-- *The determinant exponent of a Serre weight is determined modulo $`\mathcal{l} - 1`.* For
$`n < \mathcal{l}`, a linear automorphism of the forms of degree {lean}`n` intertwining
$`\sigma_{n,m}` with $`\sigma_{n,m'}` forces {lean}`m ≡ m' [ZMOD ℓ - 1]`. It carries the line of
$`x^n`, the vectors fixed by the upper unitriangular matrices, to itself, and
$`\operatorname{diag}(a, 1)` acts on that line by $`a^{m+n}` on one side and by $`a^{m'+n}` on the
other; taking $`a` reducing to a generator of $`\mathbb{F}_{\mathcal{l}}^\times` gives the
congruence. -/
private theorem modEq_of_linearEquiv {n : ℕ} (hn : n < ℓ) {m m' : ℤ}
    (F : homogeneousSubmodule (Fin 2) k n ≃ₗ[k] homogeneousSubmodule (Fin 2) k n)
    (hF : ∀ g v, F (serreWeight ℓ k n m g v) = serreWeight ℓ k n m' g (F v)) :
    m ≡ m' [ZMOD (ℓ - 1 : ℕ)] := by
  set v₀ : homogeneousSubmodule (Fin 2) k n := ⟨X 0 ^ n, isHomogeneous_X_pow 0 n⟩
  have hv₀ : F v₀ ≠ 0 := (map_ne_zero_iff F F.injective).mpr fun h ↦
    pow_ne_zero n (X_ne_zero (0 : Fin 2)) (congrArg Subtype.val h)
  -- `F v₀` is fixed by the lifts of the upper unitriangular matrices with parameters `0, …, n`, so
  -- it is a multiple of `xⁿ`.
  obtain ⟨c, hc⟩ : ∃ c : k, (F v₀ : MvPolynomial (Fin 2) k) = c • X 0 ^ n := by
    refine exists_eq_smul_X_zero_pow_of_polynomialAction_transvection_eq
      (injective_natCast_fin_of_factorial_ne_zero
        ((IsUnit.natCast_factorial_iff_of_charP ℓ).mpr hn).ne_zero)
      (F v₀).property fun j ↦ ?_
    set g : GL (Fin 2) ℤ_[ℓ] := transvectionUnit (i := 0) (j := 1) (by decide) (j : ℤ_[ℓ])
    have hg : (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k) (GeneralLinearGroup.map
        PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k) = transvection 0 1 (j : k) := by
      simp [g]
    have hfix : serreWeight ℓ k n m g v₀ = v₀ := Subtype.ext <| by
      simp [v₀, coe_serreWeight_apply_of_map_eq_transvection hg, transvection, Matrix.one_apply]
    rw [← coe_serreWeight_apply_of_map_eq_transvection (m := m') hg, ← hF, hfix]
  -- A matrix reducing to `diag(a, 1)`, with `a` reducing to a generator `a₀` of `𝔽_ℓ^×`.
  obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  set r := (a₀ : ZMod ℓ).val
  have hr : ((r : ℕ) : ZMod ℓ) = a₀ := ZMod.natCast_zmod_val _
  have hru : IsUnit ((r : ℕ) : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr <|
    PadicInt.norm_natCast_eq_one_iff.mpr ((ZMod.isUnit_iff_coprime r ℓ).mp (hr ▸ a₀.isUnit)).symm
  set u : kˣ := Units.map (ZMod.castHom dvd_rfl k : ZMod ℓ →* k) a₀
  set g := GeneralLinearGroup.diagonal ![hru.unit, 1]
  have hg : (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k) (GeneralLinearGroup.map
      PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k) = diagonal ![(u : k), 1] := by
    rw [map_diagGL, map_diagGL, GeneralLinearGroup.coe_diagonal_apply]
    simp [u, ← hr]
  -- Comparing the two eigenvalues of `g` on the line of `F v₀`.
  have hcomp := hF g v₀
  rw [coe_serreWeight_apply_of_map_eq_diagonal hg (c := 1) (one_smul k _).symm, map_smul,
    coe_serreWeight_apply_of_map_eq_diagonal hg hc] at hcomp
  have hu : u ^ m = u ^ m' := Units.ext <|
    mul_right_cancel₀ (pow_ne_zero n u.ne_zero) (smul_left_injective k hv₀ hcomp)
  rw [← map_zpow, ← map_zpow] at hu
  have hord : orderOf a₀ = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha₀, Nat.card_eq_fintype_card, ZMod.card_units]
  exact hord ▸ zpow_eq_zpow_iff_modEq.mp (Units.map_injective (ZMod.castHom dvd_rfl k).injective hu)

/-- *Classification of isomorphisms between Serre weights*: for $`n < \mathcal{l}`, the Serre
weights $`\sigma_{n,m}` and $`\sigma_{n',m'}` are isomorphic exactly when $`n = n'` and
{lean}`m ≡ m' [ZMOD ℓ - 1]`. Thus $`\sigma_{n,m}` for $`0 \le n \le \mathcal{l} - 1` and {lean}`m`
modulo $`\mathcal{l} - 1` are $`\mathcal{l} (\mathcal{l} - 1)` pairwise non-isomorphic irreducible
representations of $`\operatorname{GL}_2(\mathbb{Z}_{\mathcal{l}})`. -/
theorem nonempty_equiv_serreWeight_iff {n n' : ℕ} (hn : n < ℓ) {m m' : ℤ} :
    Nonempty (Representation.Equiv (serreWeight ℓ k n m) (serreWeight ℓ k n' m')) ↔
      n = n' ∧ m ≡ m' [ZMOD (ℓ - 1 : ℕ)] := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hnn, h⟩ ↦ ?_⟩
  · -- The dimensions `n + 1` and `n' + 1` agree.
    have hnn : n = n' := by
      simpa [finrank_homogeneousSubmodule_fin_two] using e.toLinearEquiv.finrank_eq
    subst hnn
    exact ⟨rfl, modEq_of_linearEquiv hn e.toLinearEquiv e.toIntertwiningMap.isIntertwining⟩
  · subst hnn
    exact ⟨serreWeight_eq_of_modEq (k := k) (n := n) h ▸ Representation.Equiv.refl _⟩

end TauCeti
