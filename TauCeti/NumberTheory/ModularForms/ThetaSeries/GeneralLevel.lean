/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.BoundedAtCusp
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke–Schoeneberg theorem

For an even full lattice $`L` of rank $`2k` and level $`N`, its theta series is a modular form of
weight $`k` on $`\Gamma_1(N)` with quadratic nebentypus {name}`ZLattice.IsEven.nebentypus`. This
file extends the evaluated Gauss-sum transformation law to every matrix of $`\Gamma_0(N)` and
bundles the result as {forward}`ZLattice.thetaFormOfLevel`. Membership in
{name}`TauCeti.modFormCharSpace` records the nebentypus in the diamond-eigenspace convention,
without introducing a new type of modular form, and
{forward}`ZLattice.mcast_thetaFormOfLevel_mem_modFormCharSpace` transports this membership across a
computed level $`\operatorname{level}(L) = N` to any Dirichlet character modulo $`N` agreeing on
units with the Kronecker symbol of $`\operatorname{signedDiscr}(L)`.

Because {forward (full := ZLattice.thetaFormOfLevel)}`thetaFormOfLevel` is nonzero, its nebentypus
in {name}`TauCeti.modFormCharSpace` is uniquely determined. In particular, $`\Theta_L` is
slash-invariant in weight $`k` under all of $`\Gamma_0(\operatorname{level}(L))` if and only if its
nebentypus is trivial — equivalently, when $`\operatorname{signedDiscr}(L)` is a square
({name}`ZLattice.IsEven.nebentypus_eq_one_iff_isSquare`). In that case
{name}`TauCeti.modFormCharSpaceOneEquiv` descends
{forward (full := ZLattice.thetaFormOfLevel)}`thetaFormOfLevel` from
$`\Gamma_1(\operatorname{level}(L))` to a modular form {forward}`ZLattice.thetaFormGamma0` on the
bare congruence subgroup $`\Gamma_0(\operatorname{level}(L))`.

The reduction to matrices with positive lower-left and positive odd upper-left entries uses
translation invariance and the character parity $`\chi(-1) = (-1)^k`. Holomorphy and boundedness at
all rational cusps are supplied by the analytic theory of theta series. The coefficients are the
representation numbers of $`L`; when $`L` is unimodular both bundled constructions agree with the
level-one theta form, viewed on the smaller subgroup. Because its constant term at $`\infty` is
$`1`, the theta form is never a cusp form, and every diamond operator $`\langle d\rangle` acts on it
by the scalar $`\chi_L(d)`.

## Main definitions

* {forward}`ZLattice.thetaFormOfLevel`: the theta series of an even full lattice $`L` of rank $`2k`,
  as a weight-$`k` modular form on $`\Gamma_1(\operatorname{level}(L))`.
* {forward}`ZLattice.thetaFormGamma0`: when $`\operatorname{nebentypus}_{\mathbb{C}}(hL) = 1`, the
  descent of {forward (full := ZLattice.thetaFormOfLevel)}`thetaFormOfLevel` to a weight-$`k`
  modular form on $`\Gamma_0(\operatorname{level}(L))` via {name}`TauCeti.modFormCharSpaceOneEquiv`.

## Main statements

* {forward}`ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0`,
  {forward}`ZLattice.IsEven.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0`: the
  Hecke–Schoeneberg transformation law on $`\Gamma_0(\operatorname{level}(L))` in nebentypus and
  Kronecker-symbol form.
* {forward}`ZLattice.thetaFormOfLevel_mem_modFormCharSpace`,
  {forward}`ZLattice.thetaFormOfLevel_mem_modFormCharSpace_iff`,
  {forward}`ZLattice.thetaFormOfLevel_mem_modFormCharSpace_equivToUnitHom_iff`,
  {forward}`ZLattice.thetaFormOfLevel_mem_modFormCharSpace_one_iff`,
  {forward}`ZLattice.mcast_thetaFormOfLevel_mem_modFormCharSpace`: membership of
  {forward (full := ZLattice.thetaFormOfLevel)}`thetaFormOfLevel` (and its cast along
  $`\operatorname{level}(L) = N`) in {name}`TauCeti.modFormCharSpace`, and uniqueness of its
  nebentypus.
* {forward}`ZLattice.diamondOp_thetaFormOfLevel`, {forward}`ZLattice.diamondOpNat_thetaFormOfLevel`:
  diamond-operator action on {forward (full := ZLattice.thetaFormOfLevel)}`thetaFormOfLevel`.
* {forward}`ZLattice.IsEven.forall_thetaSeries_slash_eq_self_iff_nebentypus_eq_one`,
  {forward}`ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0_of_nebentypus_eq_one`,
  {forward}`ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0_of_isSquare`: $`\Theta_L` is
  $`\Gamma_0(\operatorname{level}(L))`-invariant in weight $`k` if and only if $`\chi_L = 1` (in
  particular when $`\operatorname{signedDiscr}(L)` is a square).
* {forward}`ZLattice.coe_thetaFormGamma0`, {forward}`ZLattice.restrict_thetaFormGamma0`,
  {forward}`ZLattice.modFormCharSpaceOneEquiv_symm_thetaFormGamma0`,
  {forward}`ZLattice.qExpansion_thetaFormGamma0_coeff`, {forward}`ZLattice.thetaFormGamma0_ne_zero`,
  {forward}`ZLattice.not_isCuspForm_thetaFormGamma0`,
  {forward}`ZLattice.thetaFormGamma0_eq_restrict_thetaForm`: coercion, compatibility with
  {forward (full := ZLattice.thetaFormOfLevel)}`thetaFormOfLevel` and {name}`ZLattice.thetaForm`,
  Fourier coefficients, nonvanishing, and noncuspidality for
  {forward (full := ZLattice.thetaFormGamma0)}`thetaFormGamma0`.

## References

* B. Schoeneberg, _Elliptic Modular Functions_, Chapter IX.
* W. Ebeling, _Lattices and Codes_, third edition, Chapter 3.
-/

public section

open Module Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- *The Hecke–Schoeneberg transformation law.* The theta series of an even full lattice of rank
$`2k` transforms under every matrix of $`\Gamma_0(\operatorname{level}(L))` by its quadratic
nebentypus evaluated at the lower-right entry. -/
theorem IsEven.thetaSeries_slash_of_mem_Gamma0 (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 (level L)) :
    thetaSeries L ∣[(k : ℤ)] A =
      hL.nebentypus ℂ ⟨k, by omega⟩ (A 1 1 : ℤ) • thetaSeries L := by
  borelize E
  have hE : Even (finrank ℝ E) := ⟨k, by omega⟩
  apply TauCeti.ModularForm.slash_eq_smul_of_mem_Gamma0_of_pos_odd
    (by simpa using hL.nebentypus_neg_one hE hk)
    (hL.thetaSeries_slash_T _) ?_ hA
  intro B hB hc ha hao
  obtain ⟨a, haeq⟩ := Int.eq_ofNat_of_zero_le ha.le
  obtain ⟨c, hceq⟩ := Int.eq_ofNat_of_zero_le hc.le
  have haodd : Odd a := by rw [haeq] at hao; exact_mod_cast hao
  have hN : level L ∣ c := by
    have h := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hB
    rw [hceq] at h
    exact_mod_cast h
  have hunit := CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hB
  have haN : IsCoprime (a : ℤ) (level L) := by
    rw [← haeq]
    exact isCoprime_comm.mp ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp hunit)
  have hchar : hL.nebentypus ℂ hE (a : ℤ) = hL.nebentypus ℂ hE (B 1 1 : ℤ) := by
    rw [← haeq]
    exact ((hL.nebentypus_isQuadratic hE).apply_one_one_eq_apply_zero_zero_of_mem_Gamma0 hB).symm
  rw [hL.thetaSeries_slash_eq_jacobiSym_smul hk B haeq hceq haodd hN,
    ← signedDiscr_of_finrank_eq L hk, ← hchar, hL.nebentypus_intCast hE haN,
    TauCeti.kroneckerSym_eq_jacobiSym _ haodd]

/-- *Kronecker-symbol form of the Hecke–Schoeneberg transformation law.* Since the lower-right entry
of any matrix in $`\Gamma_0(\operatorname{level}(L))` is coprime to {lean}`level L`, the
transformation scalar equals the Kronecker symbol {lean}`(signedDiscr L / A 1 1)`. -/
theorem IsEven.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0 (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 (level L)) :
    thetaSeries L ∣[(k : ℤ)] A =
      (TauCeti.kroneckerSym (signedDiscr L) (A 1 1) : ℂ) • thetaSeries L := by
  rw [hL.thetaSeries_slash_of_mem_Gamma0 hk hA,
    hL.nebentypus_intCast ⟨k, by omega⟩
      (CongruenceSubgroup.isCoprime_apply_one_one_of_mem_Gamma0 hA)]

/-- The theta series of an even full lattice of rank $`2k`, as a modular form on
$`\Gamma_1(\operatorname{level}(L))` of weight {lean}`k`. Its character-space membership is
{forward}`ZLattice.thetaFormOfLevel_mem_modFormCharSpace`. -/
noncomputable def thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    ModularForm ((CongruenceSubgroup.Gamma1 (level L)).map (mapGL ℝ)) k where
  toFun := thetaSeries L
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      hL.thetaSeries_slash_of_mem_Gamma0 hk (CongruenceSubgroup.Gamma1_le_Gamma0 _ hA)]
    have hd := (CongruenceSubgroup.mem_Gamma1_iff.mp hA).2
    rw [hd, map_one, one_smul]
  holo' := mdifferentiable_thetaSeries L
  bdd_at_cusps' hc := hL.isBoundedAt_thetaSeries hk (hc.mono (Subgroup.map_le_range _ _))

/-- The underlying function of the general-level theta form is the lattice theta series. -/
@[simp]
theorem coe_thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    ⇑(thetaFormOfLevel hL hk) = thetaSeries L := (rfl)

/-- The general-level theta form lies in the character space of the lattice nebentypus.
Equivalently, it satisfies the classical nebentypus law on $`\Gamma_0(\operatorname{level}(L))`. -/
theorem thetaFormOfLevel_mem_modFormCharSpace (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk ∈
      TauCeti.modFormCharSpace k (MulChar.equivToUnitHom (hL.nebentypus ℂ ⟨k, by omega⟩)) := by
  apply (TauCeti.mem_modFormCharSpace_iff_nebentypus _ _ _).mpr
  intro A
  simpa only [coe_thetaFormOfLevel, MulChar.coe_equivToUnitHom,
    MonoidHom.coe_toHomUnits, CongruenceSubgroup.Gamma0Map_apply, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
    hL.thetaSeries_slash_of_mem_Gamma0 hk A.property

/-- The coefficients of the theta form in $`q = \exp(2 \pi i \tau)` are representation numbers. -/
theorem qExpansion_thetaFormOfLevel_coeff (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (m : ℕ) :
    (qExpansion 1 (thetaFormOfLevel hL hk)).coeff m = representationNumber L (2 * m) := by
  rw [coe_thetaFormOfLevel, hL.qExpansion_thetaSeries_coeff]

/-- The general-level theta form is nonzero. -/
@[simp]
theorem thetaFormOfLevel_ne_zero (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk ≠ 0 :=
  ne_zero_of_coe_eq_thetaSeries L (coe_thetaFormOfLevel hL hk)

/-- The general-level theta form is not a cusp form: its constant term at $`\infty` is $`1`. -/
@[simp]
theorem not_isCuspForm_thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    ¬ ModularForm.IsCuspForm (thetaFormOfLevel hL hk) := by
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  exact not_isCuspForm_of_coe_eq_thetaSeries L (coe_thetaFormOfLevel hL hk)

/-- Every diamond operator $`\langle d\rangle` acts on the general-level theta form by the
eigenvalue $`\chi_L(d)`, where $`\chi_L` is the nebentypus of {lean}`L`. -/
@[simp]
theorem diamondOp_thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (d : (ZMod (level L))ˣ) :
    TauCeti.diamondOp (k : ℤ) d (thetaFormOfLevel hL hk) =
      (hL.nebentypus ℂ ⟨k, by omega⟩ (d : ZMod (level L)) : ℂ) •
        thetaFormOfLevel hL hk := by
  simpa only [MulChar.coe_equivToUnitHom] using
    TauCeti.diamondOp_apply_of_mem_modFormCharSpace (k : ℤ)
      (MulChar.equivToUnitHom (hL.nebentypus ℂ ⟨k, by omega⟩)) d
      (thetaFormOfLevel_mem_modFormCharSpace hL hk)

/-- Every natural-number diamond operator $`\langle n\rangle` acts on the general-level theta form
by the eigenvalue $`\chi_L(n)` (which is $`0` when {lean}`n` is not coprime to {lean}`level L`). -/
@[simp]
theorem diamondOpNat_thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k) (n : ℕ) :
    TauCeti.diamondOpNat (N := level L) (k : ℤ) n (thetaFormOfLevel hL hk) =
      (hL.nebentypus ℂ ⟨k, by omega⟩ (n : ZMod (level L)) : ℂ) •
        thetaFormOfLevel hL hk := by
  rw [TauCeti.diamondOpNat_apply_of_mem_modFormCharSpace _ _ n
    (thetaFormOfLevel_mem_modFormCharSpace hL hk)]
  split_ifs with hn
  · simp only [MulChar.coe_equivToUnitHom, ZMod.coe_unitOfCoprime]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_smul]

/-- For an even unimodular lattice, the general-level construction is the restriction of the
level-one theta form. In this case {lean}`level L = 1` by {name}`ZLattice.IsEven.level_eq_one_iff`.
-/
theorem thetaFormOfLevel_eq_restrict_thetaForm (hL : IsEven L) (hU : IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk =
      (thetaForm hL hU hk).restrict (Subgroup.map_le_range _ _) := by
  apply ModularForm.ext
  exact congrFun (by rw [ModularForm.coe_restrict, coe_thetaForm, coe_thetaFormOfLevel])

/-- Transporting {name}`thetaFormOfLevel` along a computed level {lean}`level L = N` lands in the
character space of any Dirichlet character modulo {lean}`N` whose values on integers coprime to
{lean}`N` agree with the Kronecker symbol of {lean}`signedDiscr L`. -/
theorem mcast_thetaFormOfLevel_mem_modFormCharSpace (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {N : ℕ} (hN : level L = N)
    {hΓ : (CongruenceSubgroup.Gamma1 N).map (mapGL ℝ) =
      (CongruenceSubgroup.Gamma1 (level L)).map (mapGL ℝ)}
    {χ : DirichletCharacter ℂ N}
    (hχ : ∀ a : ℤ, IsCoprime a N → χ a = (TauCeti.kroneckerSym (signedDiscr L) a : ℂ)) :
    (thetaFormOfLevel hL hk).mcast rfl hΓ ∈
      TauCeti.modFormCharSpace k (MulChar.equivToUnitHom χ) := by
  apply (TauCeti.mem_modFormCharSpace_iff_nebentypus _ _ _).mpr
  intro A
  have hA : (A : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 (level L) := hN ▸ A.property
  have haN : IsCoprime ((A : SL(2, ℤ)) 1 1) N :=
    CongruenceSubgroup.isCoprime_apply_one_one_of_mem_Gamma0 A.property
  simpa only [ModularForm.coe_mcast, coe_thetaFormOfLevel, MulChar.coe_equivToUnitHom,
    MonoidHom.coe_toHomUnits, CongruenceSubgroup.Gamma0Map_apply, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← hχ _ haN] using
    hL.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0 hk hA

/-! ### Uniqueness of the nebentypus and trivial-nebentypus $`\Gamma_0(\operatorname{level}(L))`
forms -/

/-- Because {name}`thetaFormOfLevel` is nonzero, its nebentypus in {name}`TauCeti.modFormCharSpace`
is uniquely determined and equals {name}`MulChar.equivToUnitHom` of
{name}`ZLattice.IsEven.nebentypus`. -/
theorem thetaFormOfLevel_mem_modFormCharSpace_iff (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (χ : (ZMod (level L))ˣ →* ℂˣ) :
    thetaFormOfLevel hL hk ∈ TauCeti.modFormCharSpace k χ ↔
      χ = MulChar.equivToUnitHom (hL.nebentypus ℂ ⟨k, by omega⟩) :=
  ⟨fun h ↦ TauCeti.eq_of_mem_modFormCharSpace_of_ne_zero h
    (thetaFormOfLevel_mem_modFormCharSpace hL hk) (thetaFormOfLevel_ne_zero hL hk),
    fun h ↦ h ▸ thetaFormOfLevel_mem_modFormCharSpace hL hk⟩

/-- For a Dirichlet character {lean}`ψ` modulo {lean}`level L`, the general-level theta form lies in
the {lean}`ψ`-character space if and only if {lean}`ψ` is the lattice's nebentypus. -/
theorem thetaFormOfLevel_mem_modFormCharSpace_equivToUnitHom_iff (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) (ψ : DirichletCharacter ℂ (level L)) :
    thetaFormOfLevel hL hk ∈ TauCeti.modFormCharSpace k (MulChar.equivToUnitHom ψ) ↔
      ψ = hL.nebentypus ℂ ⟨k, by omega⟩ := by
  rw [thetaFormOfLevel_mem_modFormCharSpace_iff, MulChar.equivToUnitHom.apply_eq_iff_eq]

/-- The general-level theta form has trivial nebentypus if and only if the lattice's nebentypus is
$`1`. -/
theorem thetaFormOfLevel_mem_modFormCharSpace_one_iff (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk ∈
        TauCeti.modFormCharSpace k (1 : (ZMod (level L))ˣ →* ℂˣ) ↔
      hL.nebentypus ℂ ⟨k, by omega⟩ = 1 := by
  rw [← MulChar.mulEquivToUnitHom.map_one, MulChar.mulEquivToUnitHom_apply,
    thetaFormOfLevel_mem_modFormCharSpace_equivToUnitHom_iff, eq_comm]

/-- The theta series of an even full lattice of rank $`2k` is slash-invariant in weight {lean}`k`
under all of $`\Gamma_0(\operatorname{level}(L))` if and only if its nebentypus is trivial. -/
theorem IsEven.forall_thetaSeries_slash_eq_self_iff_nebentypus_eq_one (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) :
    (∀ A ∈ CongruenceSubgroup.Gamma0 (level L),
        thetaSeries L ∣[(k : ℤ)] A = thetaSeries L) ↔
      hL.nebentypus ℂ ⟨k, by omega⟩ = 1 := by
  rw [← thetaFormOfLevel_mem_modFormCharSpace_one_iff hL hk, TauCeti.mem_modFormCharSpace_one_iff]
  refine ⟨fun h γ hγ ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := hγ
    simpa only [coe_thetaFormOfLevel, ModularForm.SL_slash,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using h A hA
  · simpa only [coe_thetaFormOfLevel, ModularForm.SL_slash,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
      h (mapGL ℝ A) (Subgroup.mem_map_of_mem _ hA)

/-- When the nebentypus of an even full lattice of rank $`2k` is trivial, its theta series is
invariant in weight {lean}`k` under every matrix of $`\Gamma_0(\operatorname{level}(L))`. -/
theorem IsEven.thetaSeries_slash_of_mem_Gamma0_of_nebentypus_eq_one (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 (level L)) :
    thetaSeries L ∣[(k : ℤ)] A = thetaSeries L :=
  (hL.forall_thetaSeries_slash_eq_self_iff_nebentypus_eq_one hk).mpr hχ A hA

/-- When the signed discriminant of an even full lattice of rank $`2k` is a square, its theta series
is invariant in weight {lean}`k` under every matrix of $`\Gamma_0(\operatorname{level}(L))`. -/
theorem IsEven.thetaSeries_slash_of_mem_Gamma0_of_isSquare (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) (hD : IsSquare (signedDiscr L)) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 (level L)) :
    thetaSeries L ∣[(k : ℤ)] A = thetaSeries L :=
  hL.thetaSeries_slash_of_mem_Gamma0_of_nebentypus_eq_one hk
    ((hL.nebentypus_eq_one_iff_isSquare ⟨k, by omega⟩).mpr hD) hA

/-- *The $`\Gamma_0` theta form of an even lattice with trivial nebentypus.* When the nebentypus of
an even full lattice {lean}`L` of rank $`2k` is trivial — equivalently, when {lean}`signedDiscr L`
is a square ({name}`ZLattice.IsEven.nebentypus_eq_one_iff_isSquare`) — its theta series descends
from $`\Gamma_1(\operatorname{level}(L))` to a modular form of weight {lean}`k` on
$`\Gamma_0(\operatorname{level}(L))` via {name}`TauCeti.modFormCharSpaceOneEquiv`. -/
noncomputable def thetaFormGamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    ModularForm ((CongruenceSubgroup.Gamma0 (level L)).map (mapGL ℝ)) k :=
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  TauCeti.modFormCharSpaceOneEquiv (level L) k
    ⟨thetaFormOfLevel hL hk, (thetaFormOfLevel_mem_modFormCharSpace_one_iff hL hk).mpr hχ⟩

/-- The underlying function of the $`\Gamma_0` theta form is the lattice theta series. -/
@[simp]
theorem coe_thetaFormGamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    ⇑(thetaFormGamma0 hL hk hχ) = thetaSeries L := by
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  exact (TauCeti.coe_modFormCharSpaceOneEquiv_apply _).trans (coe_thetaFormOfLevel hL hk)

/-- Restricting {name}`thetaFormGamma0` from $`\Gamma_0(\operatorname{level}(L))` to
$`\Gamma_1(\operatorname{level}(L))` recovers {name}`thetaFormOfLevel`. -/
@[simp]
theorem restrict_thetaFormGamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    (thetaFormGamma0 hL hk hχ).restrict
        (CongruenceSubgroup.Gamma1_map_le_Gamma0_map (level L)) =
      thetaFormOfLevel hL hk := by
  ext τ
  simp

/-- The inverse of {name}`TauCeti.modFormCharSpaceOneEquiv` sends {name}`thetaFormGamma0` to
{name}`thetaFormOfLevel` in the trivial-character subspace. -/
@[simp]
theorem modFormCharSpaceOneEquiv_symm_thetaFormGamma0 [NeZero (level L)] (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    (TauCeti.modFormCharSpaceOneEquiv (level L) k).symm (thetaFormGamma0 hL hk hχ) =
      ⟨thetaFormOfLevel hL hk, (thetaFormOfLevel_mem_modFormCharSpace_one_iff hL hk).mpr hχ⟩ := by
  ext1
  rw [TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply, restrict_thetaFormGamma0]

/-- The coefficients of the $`\Gamma_0` theta form in $`q = \exp(2 \pi i \tau)` are representation
numbers. -/
theorem qExpansion_thetaFormGamma0_coeff (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) (m : ℕ) :
    (qExpansion 1 (thetaFormGamma0 hL hk hχ)).coeff m = representationNumber L (2 * m) := by
  rw [coe_thetaFormGamma0, hL.qExpansion_thetaSeries_coeff]

/-- The $`\Gamma_0` theta form is nonzero. -/
@[simp]
theorem thetaFormGamma0_ne_zero (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    thetaFormGamma0 hL hk hχ ≠ 0 :=
  ne_zero_of_coe_eq_thetaSeries L (coe_thetaFormGamma0 hL hk hχ)

/-- The $`\Gamma_0` theta form is not a cusp form: its constant term at $`\infty` is $`1`. -/
@[simp]
theorem not_isCuspForm_thetaFormGamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    ¬ ModularForm.IsCuspForm (thetaFormGamma0 hL hk hχ) := by
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  exact not_isCuspForm_of_coe_eq_thetaSeries L (coe_thetaFormGamma0 hL hk hχ)

/-- For an even unimodular lattice, {name}`thetaFormGamma0` is the restriction of the level-one
theta form {name}`ZLattice.thetaForm`. -/
theorem thetaFormGamma0_eq_restrict_thetaForm (hL : IsEven L) (hU : IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) :
    thetaFormGamma0 hL hk (hL.nebentypus_eq_one_of_isUnimodular _ hU) =
      (thetaForm hL hU hk).restrict (Subgroup.map_le_range _ _) := by
  ext τ
  simp

end ZLattice
