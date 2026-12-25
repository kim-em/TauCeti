/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.CongruenceLevel
public import Mathlib.GroupTheory.Commensurable
import TauCeti.Data.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Arithmetic subgroups of the real symplectic group

Siegel modular forms of degree $`g` are automorphic under subgroups of the real symplectic group
$`\operatorname{Sp}_{2g}(\mathbb{R})` ({forward_lean}`TauCeti.GLSymplectic (Fin g) ℝ`) that are
commensurable with the *Siegel modular group* $`\Gamma_g`, the image of
$`\operatorname{Sp}_{2g}(\mathbb{Z})`. This file sets up these groups, generalising Mathlib's
degree-one theory of
{name (scope := "Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups")}`Subgroup.IsArithmetic`
from $`\operatorname{GL}(2, \mathbb{R})` to the symplectic group of an arbitrary finite index type
$`l`.

The congruence level subgroups $`\Gamma(f)`, $`\Gamma_1(f)` and $`\Gamma_0(f)` of the symplectic
group at a ring morphism $`f` ({name}`TauCeti.GLSymplectic.Gamma`,
{name}`TauCeti.GLSymplectic.Gamma1`, {name}`TauCeti.GLSymplectic.Gamma0`) are defined in
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.CongruenceLevel`. For $`f` the
cast {name}`Int.castRingHom` into {name}`ZMod` $`N` they are Siegel's $`\Gamma_g(N)`,
$`\Gamma_1^{(g)}(N)` and $`\Gamma_0^{(g)}(N)`, and here they are read in
$`\operatorname{Sp}_{2g}(\mathbb{R})` through their images.

{forward}`TauCeti.GLSymplectic.siegelModularGroup` of $`l` is the image $`\Gamma_g` of
$`\operatorname{Sp}_{2g}(\mathbb{Z})` in $`\operatorname{Sp}_{2g}(\mathbb{R})`, and a subgroup of
$`\operatorname{Sp}_{2g}(\mathbb{R})` is *arithmetic* ({forward}`TauCeti.GLSymplectic.IsArithmetic`)
if it is commensurable with $`\Gamma_g`. The image of a subgroup of
$`\operatorname{Sp}_{2g}(\mathbb{Z})` is arithmetic exactly when the subgroup has finite index
({forward}`TauCeti.GLSymplectic.isArithmetic_map_iff_finiteIndex`). Consequently every *congruence
subgroup*, a subgroup $`\Gamma` with $`\Gamma(f) \le \Gamma \le \Gamma_g` for a reduction $`f` of
$`\mathbb{Z}` onto a finite ring, is arithmetic
({forward}`TauCeti.GLSymplectic.isArithmetic_of_map_Gamma_le`). In particular the images of
$`\Gamma_g(N)`, $`\Gamma_1^{(g)}(N)` and $`\Gamma_0^{(g)}(N)` are arithmetic for $`N \ge 1`. For
$`N = 0`, reduction is the identity of $`\mathbb{Z}`, so $`\Gamma_g(0)` is trivial.

The *translation group* (group of strict periods) $`L_{\Gamma}` of a subgroup
$`\Gamma \le \operatorname{Sp}_{2g}(\mathbb{R})` ({forward}`TauCeti.GLSymplectic.strictPeriods`) is
the additive group of the real matrices $`S` whose translation
$`n(S) = \begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}` ({name}`TauCeti.GLSymplectic.upperUnipotent`)
lies in $`\Gamma`; its elements are symmetric. A function invariant under $`\Gamma` is periodic
under $`\tau \mapsto \tau + S` for $`S \in L_{\Gamma}`, so $`L_{\Gamma}` indexes Fourier expansions.
For arithmetic $`\Gamma` it is a lattice in the symmetric real matrices; this file does not prove
that in general, but computes it in the basic cases: for the Siegel modular group, $`\Gamma_1(f)`
and $`\Gamma_0(f)` it is $`\operatorname{Sym}_g(\mathbb{Z})`, the symmetric integral matrices, while
for $`\Gamma(f)` it consists of the symmetric integral matrices killed by $`f`, which for
$`\Gamma_g(N)` is $`N \cdot \operatorname{Sym}_g(\mathbb{Z})`.

Finally, $`-1` lies in $`\Gamma_0^{(g)}(N)` for every $`N`, and in $`\Gamma_g(N)` exactly when
$`N \mid 2`, that is, for $`N \ge 1`, exactly when $`N \le 2`.

## Main definitions

* {forward}`TauCeti.GLSymplectic.siegelModularGroup`: the Siegel modular group
  $`\Gamma_g \le \operatorname{Sp}_{2g}(\mathbb{R})`.
* {forward}`TauCeti.GLSymplectic.IsArithmetic`: commensurability with $`\Gamma_g`.
* {forward}`TauCeti.GLSymplectic.strictPeriods`: the translation group $`L_{\Gamma}`.

## Main results

* {forward}`TauCeti.GLSymplectic.mem_siegelModularGroup_iff`: membership in $`\Gamma_g`.
* {forward}`TauCeti.GLSymplectic.isArithmetic_map_iff_finiteIndex`: images of subgroups of
  $`\operatorname{Sp}_{2g}(\mathbb{Z})` are arithmetic exactly when they have finite index.
* {forward}`TauCeti.GLSymplectic.isArithmetic_of_map_Gamma_le`: congruence subgroups are arithmetic.
* {forward}`TauCeti.GLSymplectic.mem_strictPeriods_iff_upperUnipotent_mem`: $`S \in L_{\Gamma}`
  exactly when $`S` is symmetric and $`n(S) \in \Gamma`.
* {forward}`TauCeti.GLSymplectic.mem_strictPeriods_map_iff`: the translation group of the image of a
  subgroup $`\Gamma \le \operatorname{Sp}_{2g}(\mathbb{Z})` consists of the real images of the
  symmetric integral $`T` with $`n(T) \in \Gamma`.
* {forward}`TauCeti.GLSymplectic.mem_strictPeriods_siegelModularGroup_iff`,
  {forward}`TauCeti.GLSymplectic.mem_strictPeriods_map_Gamma_iff`,
  {forward}`TauCeti.GLSymplectic.mem_strictPeriods_map_Gamma_zmod_iff`,
  {forward}`TauCeti.GLSymplectic.strictPeriods_map_Gamma1`,
  {forward}`TauCeti.GLSymplectic.strictPeriods_map_Gamma0`: the translation groups of $`\Gamma_g`,
  $`\Gamma(f)`, $`\Gamma_g(N)`, $`\Gamma_1(f)` and $`\Gamma_0(f)`.
* {forward}`TauCeti.GLSymplectic.mem_map_Gamma_iff_two_eq_zero_of_coe_eq_neg_one`,
  {forward}`TauCeti.GLSymplectic.mem_map_Gamma_iff_dvd_two_of_coe_eq_neg_one` and
  {forward}`TauCeti.GLSymplectic.mem_map_Gamma0_of_coe_eq_neg_one`: $`-1 \in \Gamma(f)` exactly when
  $`f` kills $`2`, so $`-1 \in \Gamma_g(N)` exactly when $`N \mid 2`, and $`-1 \in \Gamma_0(f)` for
  every $`f`, in particular $`-1 \in \Gamma_0^{(g)}(N)`.

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of Modular Forms*
  (2008), §§2–4: the groups $`\Gamma_g`, $`\Gamma_g(N)`, $`\Gamma_0(N)`, arithmetic subgroups and
  the translations $`\tau \mapsto \tau + S` behind Fourier expansions.
* H. Klingen, _Introductory lectures on Siegel modular forms_ (1990), Chapter I, §§1–3.
* The arithmeticity API follows Mathlib's
  {name (scope := "Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups")}`Subgroup.IsArithmetic`
  for $`\operatorname{GL}(2, \mathbb{R})`, in
  {module -checked}`Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups` (David Loeffler).
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

/-! ### The Siegel modular group and arithmetic subgroups -/

variable (l) in
/-- The *Siegel modular group* $`\Gamma_g`: the image of the integral symplectic group
$`\operatorname{Sp}_{2g}(\mathbb{Z})` in the real symplectic group
$`\operatorname{Sp}_{2g}(\mathbb{R})`. -/
def siegelModularGroup : Subgroup (GLSymplectic l ℝ) :=
  (map l (Int.castRingHom ℝ)).range

variable (l) in
/-- The Siegel modular group is the range of the inclusion
$`\operatorname{Sp}_{2g}(\mathbb{Z}) \to \operatorname{Sp}_{2g}(\mathbb{R})`. -/
theorem siegelModularGroup_eq_range :
    siegelModularGroup l = (map l (Int.castRingHom ℝ)).range := by
  rw [siegelModularGroup]

/-- Membership in the Siegel modular group: being the real image of an integral symplectic
matrix. -/
@[simp]
theorem mem_siegelModularGroup_iff {γ : GLSymplectic l ℝ} :
    γ ∈ siegelModularGroup l ↔ ∃ M, map l (Int.castRingHom ℝ) M = γ := by
  rw [siegelModularGroup_eq_range, MonoidHom.mem_range]

variable (l) in
/-- The Siegel modular group is the image of the whole integral symplectic group. -/
theorem siegelModularGroup_eq_map_top :
    siegelModularGroup l = (⊤ : Subgroup (GLSymplectic l ℤ)).map (map l (Int.castRingHom ℝ)) := by
  rw [siegelModularGroup_eq_range, MonoidHom.range_eq_map]

/-- The image of every subgroup of $`\operatorname{Sp}_{2g}(\mathbb{Z})` lies in the Siegel modular
group. -/
theorem map_le_siegelModularGroup (Γ : Subgroup (GLSymplectic l ℤ)) :
    Γ.map (map l (Int.castRingHom ℝ)) ≤ siegelModularGroup l :=
  siegelModularGroup_eq_range l ▸ Subgroup.map_le_range _ Γ

/-- A subgroup of the real symplectic group is *arithmetic* if it is commensurable with the Siegel
modular group $`\Gamma_g`. This is the analogue of Mathlib's degree-one
{name (scope := "Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups")}`Subgroup.IsArithmetic` for
subgroups of $`\operatorname{GL}(2, \mathbb{R})`. -/
@[mk_iff]
class IsArithmetic (Γ : Subgroup (GLSymplectic l ℝ)) : Prop where
  is_commensurable : Γ.Commensurable (siegelModularGroup l)

/-- The Siegel modular group is arithmetic. -/
instance : IsArithmetic (siegelModularGroup l) :=
  ⟨.refl _⟩

/-- *The image of a subgroup of $`\operatorname{Sp}_{2g}(\mathbb{Z})` is arithmetic exactly when the
subgroup has finite index.* -/
theorem isArithmetic_map_iff_finiteIndex {Γ : Subgroup (GLSymplectic l ℤ)} :
    IsArithmetic (Γ.map (map l (Int.castRingHom ℝ))) ↔ Γ.FiniteIndex := by
  rw [isArithmetic_iff, siegelModularGroup_eq_map_top,
    Subgroup.Commensurable.map_injective_iff (map_injective Int.cast_injective),
    Subgroup.Commensurable.top_right_iff]

/-- The image of a finite-index subgroup of $`\operatorname{Sp}_{2g}(\mathbb{Z})` is arithmetic. -/
instance (Γ : Subgroup (GLSymplectic l ℤ)) [Γ.FiniteIndex] :
    IsArithmetic (Γ.map (map l (Int.castRingHom ℝ))) :=
  isArithmetic_map_iff_finiteIndex.2 ‹_›

/-- The preimage in $`\operatorname{Sp}_{2g}(\mathbb{Z})` of an arithmetic subgroup has finite
index. -/
instance IsArithmetic.finiteIndex_comap (Γ : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ] :
    (Γ.comap (map l (Int.castRingHom ℝ))).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap, ← siegelModularGroup_eq_range]
  exact IsArithmetic.is_commensurable.1.relIndex_ne_zero

/-- The intersection of two arithmetic subgroups is arithmetic. -/
instance IsArithmetic.inf (Γ Γ' : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ]
    [IsArithmetic Γ'] : IsArithmetic (Γ ⊓ Γ') :=
  ⟨IsArithmetic.is_commensurable.inf_left IsArithmetic.is_commensurable⟩

/-- *Congruence subgroups are arithmetic*: for a ring morphism {lean}`f` from $`\mathbb{Z}` to a
finite ring, a subgroup {lean}`Γ` of $`\operatorname{Sp}_{2g}(\mathbb{R})` with
$`\Gamma(f) \le \Gamma \le \Gamma_g` is arithmetic. For $`f` the cast {name}`Int.castRingHom` into
{name}`ZMod` $`N` with $`N \ge 1` these are the subgroups with
$`\Gamma_g(N) \le \Gamma \le \Gamma_g`. The bound $`\Gamma \le \Gamma_g` is needed: a subgroup of
$`\operatorname{Sp}_{2g}(\mathbb{R})` containing $`\Gamma_g(N)` need not be commensurable with
$`\Gamma_g`. -/
theorem isArithmetic_of_map_Gamma_le {S : Type*} [CommRing S] [Finite S] {f : ℤ →+* S}
    {Γ : Subgroup (GLSymplectic l ℝ)} (hf : (Gamma l f).map (map l (Int.castRingHom ℝ)) ≤ Γ)
    (hΓ : Γ ≤ siegelModularGroup l) : IsArithmetic Γ := by
  rw [← Subgroup.map_comap_eq_self hΓ, isArithmetic_map_iff_finiteIndex]
  exact Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 hf)

/-! ### Translation groups -/

/-- The *translation group* $`L_{\Gamma}` of a subgroup {lean}`Γ` of
$`\operatorname{Sp}_{2g}(\mathbb{R})`: the symmetric real matrices $`S` whose translation
$`n(S) = \begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}` lies in {lean}`Γ`. Since
$`n(S)\,n(T) = n(S + T)`, it is an additive subgroup. The symmetry condition is no restriction: any
element of {lean}`Γ` with matrix $`\begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}` forces $`S` to be
symmetric ({forward}`TauCeti.GLSymplectic.mem_strictPeriods_iff`). A form invariant under {lean}`Γ`
is periodic under $`\tau \mapsto \tau + S` for $`S \in L_{\Gamma}`, which indexes its Fourier
expansion. For arithmetic {lean}`Γ` it is a lattice in the symmetric real matrices, which is not
proved here; in general it need not be discrete (for $`\Gamma = \top` it is every symmetric matrix).
The name follows its analogue, Mathlib's degree-one
{name (scope := "Mathlib.NumberTheory.ModularForms.Cusps")}`Subgroup.strictPeriods`. -/
def strictPeriods (Γ : Subgroup (GLSymplectic l ℝ)) : AddSubgroup (Matrix l l ℝ) where
  carrier := {S | ∃ hS : S.IsSymm, upperUnipotent S hS ∈ Γ}
  add_mem' := fun ⟨hS, hSΓ⟩ ⟨hT, hTΓ⟩ ↦
    ⟨hS.add hT, by rw [upperUnipotent_add hS hT]; exact Γ.mul_mem hSΓ hTΓ⟩
  zero_mem' := ⟨isSymm_zero, by rw [upperUnipotent_zero]; exact Γ.one_mem⟩
  neg_mem' := fun ⟨hS, hSΓ⟩ ↦ ⟨hS.neg, by rw [← inv_upperUnipotent hS]; exact Γ.inv_mem hSΓ⟩

/-- Membership in the translation group, through the translation element: $`S \in L_{\Gamma}`
exactly when {lean}`S` is symmetric and $`n(S) \in \Gamma`. -/
theorem mem_strictPeriods_iff_upperUnipotent_mem {Γ : Subgroup (GLSymplectic l ℝ)}
    {S : Matrix l l ℝ} :
    S ∈ strictPeriods Γ ↔ ∃ hS : S.IsSymm, upperUnipotent S hS ∈ Γ :=
  Iff.rfl

/-- The translation group is monotone in the group. -/
theorem strictPeriods_mono {Γ Γ' : Subgroup (GLSymplectic l ℝ)} (h : Γ ≤ Γ') :
    strictPeriods Γ ≤ strictPeriods Γ' :=
  fun _ ⟨hS, hSΓ⟩ ↦ ⟨hS, h hSΓ⟩

/-- The elements of a translation group are symmetric. -/
theorem isSymm_of_mem_strictPeriods {Γ : Subgroup (GLSymplectic l ℝ)} {S : Matrix l l ℝ}
    (hS : S ∈ strictPeriods Γ) : S.IsSymm :=
  hS.1

/-- Membership in the translation group: some element of {lean}`Γ` has matrix
$`\begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}`. Such an {lean}`S` is automatically symmetric, since
$`\begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}` is symplectic only for symmetric {lean}`S`.
-/
theorem mem_strictPeriods_iff {Γ : Subgroup (GLSymplectic l ℝ)} {S : Matrix l l ℝ} :
    S ∈ strictPeriods Γ ↔
      ∃ γ ∈ Γ, ((γ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = fromBlocks 1 S 0 1 := by
  refine ⟨fun ⟨hS, h⟩ ↦ ⟨_, h, coe_upperUnipotent S hS⟩, fun ⟨γ, hγ, hγS⟩ ↦ ?_⟩
  have h := mem_iff_mem_symplecticGroup.1 γ.property
  rw [hγS, SymplecticGroup.fromBlocks_mem_iff] at h
  have hS : S.IsSymm :=
    IsSymm.ext_iff.2 fun i j ↦ by simpa using (congrFun (congrFun h.2.1 j) i).symm
  refine ⟨hS, ?_⟩
  convert hγ
  exact Subtype.ext <| Units.ext <| (coe_upperUnipotent _ _).trans hγS.symm

/-- The translation group of the image of a subgroup {lean}`Γ` of
$`\operatorname{Sp}_{2g}(\mathbb{Z})` consists of the real images of the symmetric integral matrices
$`T` with $`n(T) \in \Gamma`. This describes $`L_{\Gamma}` for every subgroup of the Siegel modular
group. -/
theorem mem_strictPeriods_map_iff {Γ : Subgroup (GLSymplectic l ℤ)}
    {S : Matrix l l ℝ} :
    S ∈ strictPeriods (Γ.map (map l (Int.castRingHom ℝ))) ↔
      ∃ (T : Matrix l l ℤ) (hT : T.IsSymm), upperUnipotent T hT ∈ Γ ∧
        T.map ((↑) : ℤ → ℝ) = S := by
  constructor
  · intro hS
    obtain ⟨-, ⟨M, hMΓ, rfl⟩, hM⟩ := mem_strictPeriods_iff.1 hS
    simp only [coe_map, Matrix.GeneralLinearGroup.val_map_apply, Int.coe_castRingHom] at hM
    have hT :
        ((M : GL (l ⊕ l) ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₂.map ((↑) : ℤ → ℝ) = S := by
      rw [← toBlocks₁₂_map, hM, toBlocks_fromBlocks₁₂]
    have hTsymm : ((M : GL (l ⊕ l) ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₂.IsSymm :=
      (isSymm_map_iff (Int.cast_injective (α := ℝ))).1 (hT ▸ isSymm_of_mem_strictPeriods hS)
    have hMeq : upperUnipotent _ hTsymm = M := by
      refine map_injective (f := Int.castRingHom ℝ) Int.cast_injective <|
        Subtype.ext <| Units.ext ?_
      simp [hM, hT]
    refine ⟨_, hTsymm, ?_, hT⟩
    rw [hMeq]
    exact hMΓ
  · rintro ⟨T, hT, hTΓ, rfl⟩
    exact mem_strictPeriods_iff.2 ⟨_, ⟨upperUnipotent T hT, hTΓ, rfl⟩, by simp⟩

/-- *The translation group of the Siegel modular group* is $`\operatorname{Sym}_g(\mathbb{Z})`: the
real images of the symmetric integral matrices. -/
theorem mem_strictPeriods_siegelModularGroup_iff {S : Matrix l l ℝ} :
    S ∈ strictPeriods (siegelModularGroup l) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [siegelModularGroup_eq_map_top, mem_strictPeriods_map_iff]
  exact ⟨fun ⟨T, hT, _, hTS⟩ ↦ ⟨T, hT, hTS⟩, fun ⟨T, hT, hTS⟩ ↦ ⟨T, hT, trivial, hTS⟩⟩

/-- *The translation group of $`\Gamma(f)`* for a ring morphism {lean}`f` out of $`\mathbb{Z}`: the
real images of the symmetric integral matrices whose reduction along {lean}`f` vanishes. -/
theorem mem_strictPeriods_map_Gamma_iff {R : Type*} [CommRing R] {f : ℤ →+* R}
    {S : Matrix l l ℝ} :
    S ∈ strictPeriods ((Gamma l f).map (map l (Int.castRingHom ℝ))) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ T.map f = 0 ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [mem_strictPeriods_map_iff]
  refine exists_congr fun T ↦ ⟨fun ⟨hT, hTΓ, hTS⟩ ↦ ⟨hT, ?_, hTS⟩, fun ⟨hT, hTf, hTS⟩ ↦
    ⟨hT, ?_, hTS⟩⟩
  · rw [mem_Gamma_iff, coe_upperUnipotent, fromBlocks_map, ← fromBlocks_one] at hTΓ
    simpa using (Matrix.fromBlocks_inj.1 hTΓ).2.1
  · rw [mem_Gamma_iff, coe_upperUnipotent, fromBlocks_map, hTf]
    simp

/-- *The translation group of $`\Gamma_g(N)`* is $`N \cdot \operatorname{Sym}_g(\mathbb{Z})`: the
real images of the symmetric integral matrices all of whose entries are divisible by {lean}`N`. -/
theorem mem_strictPeriods_map_Gamma_zmod_iff {N : ℕ} {S : Matrix l l ℝ} :
    S ∈ strictPeriods ((Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ))) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ (∀ i j, (N : ℤ) ∣ T i j) ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [mem_strictPeriods_map_Gamma_iff]
  refine exists_congr fun T ↦ and_congr_right' <| and_congr_left' ?_
  simp [← Matrix.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- *The translation group of $`\Gamma_1(f)`* is $`\operatorname{Sym}_g(\mathbb{Z})` for every
{lean}`f`: integral translations have $`A = D = 1` and $`C = 0`. In particular $`\Gamma_1^{(g)}(N)`
has translation group $`\operatorname{Sym}_g(\mathbb{Z})`. -/
theorem strictPeriods_map_Gamma1 [Nonempty l] {S : Type*} [CommRing S] (f : ℤ →+* S) :
    strictPeriods ((Gamma1 l f).map (map l (Int.castRingHom ℝ))) =
      strictPeriods (siegelModularGroup l) := by
  refine le_antisymm (strictPeriods_mono (map_le_siegelModularGroup _)) fun A hA ↦ ?_
  obtain ⟨T, hT, rfl⟩ := mem_strictPeriods_siegelModularGroup_iff.1 hA
  refine mem_strictPeriods_map_iff.2 ⟨T, hT, ?_, rfl⟩
  rw [mem_Gamma1_iff, coe_upperUnipotent]
  simp

/-- *The translation group of $`\Gamma_0(f)`* is $`\operatorname{Sym}_g(\mathbb{Z})` for every
{lean}`f`. In particular $`\Gamma_0^{(g)}(N)` has translation group
$`\operatorname{Sym}_g(\mathbb{Z})`. -/
theorem strictPeriods_map_Gamma0 [Nonempty l] {S : Type*} [CommRing S] (f : ℤ →+* S) :
    strictPeriods ((Gamma0 l f).map (map l (Int.castRingHom ℝ))) =
      strictPeriods (siegelModularGroup l) :=
  le_antisymm (strictPeriods_mono (map_le_siegelModularGroup _)) <|
    (strictPeriods_map_Gamma1 f).symm.le.trans <|
      strictPeriods_mono (Subgroup.map_mono (Gamma1_le_Gamma0 f))

/-- A real symplectic matrix equal to $`-1` is the image of the integral symplectic matrix $`-1`. -/
private theorem eq_map_neg_one {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ = map l (Int.castRingHom ℝ) ⟨-1, neg_mem (one_mem _)⟩ :=
  Subtype.ext <| Units.ext <| by
    ext i j
    simp [hγ, Matrix.one_apply, apply_ite]

/-- $`-1` lies in the image of $`\Gamma(f)` in $`\operatorname{Sp}_{2g}(\mathbb{R})` exactly when
{lean}`f` kills $`2`. -/
theorem mem_map_Gamma_iff_two_eq_zero_of_coe_eq_neg_one [Nonempty l] {S : Type*} [CommRing S]
    {f : ℤ →+* S} {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma l f).map (map l (Int.castRingHom ℝ)) ↔ (2 : S) = 0 := by
  rw [eq_map_neg_one hγ, Subgroup.mem_map_iff_mem (map_injective Int.cast_injective),
    mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one rfl]

/-- $`-1` lies in the image of $`\Gamma_g(N)` in $`\operatorname{Sp}_{2g}(\mathbb{R})` exactly when
$`N \mid 2`, that is, for $`N \ge 1`, when $`N \le 2`. -/
theorem mem_map_Gamma_iff_dvd_two_of_coe_eq_neg_one [Nonempty l] {N : ℕ}
    {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ)) ↔ N ∣ 2 := by
  rw [mem_map_Gamma_iff_two_eq_zero_of_coe_eq_neg_one hγ]
  simpa using ZMod.natCast_eq_zero_iff 2 N

/-- $`-1` lies in the image of $`\Gamma_0(f)` in $`\operatorname{Sp}_{2g}(\mathbb{R})` for every
ring morphism {lean}`f` out of $`\mathbb{Z}`; in particular $`-1 \in \Gamma_0^{(g)}(N)` for every
$`N`. -/
theorem mem_map_Gamma0_of_coe_eq_neg_one [Nonempty l] {S : Type*} [CommRing S] {f : ℤ →+* S}
    {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma0 l f).map (map l (Int.castRingHom ℝ)) := by
  rw [eq_map_neg_one hγ]
  exact Subgroup.mem_map_of_mem _ (mem_Gamma0_of_coe_eq_neg_one rfl)

end GLSymplectic

end TauCeti
