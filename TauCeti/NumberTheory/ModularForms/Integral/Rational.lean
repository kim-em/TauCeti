/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.RepresentationTheory.GaloisDescent.Coordinatewise
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp forms on $`\Gamma_1(N)` defined over a subfield of $`\mathbb{C}`

For a subfield $`K` of $`\mathbb{C}`, the cusp forms on $`\Gamma_1(N)` whose $`q`-expansion
coefficients at $`\infty` lie in $`K` form a $`K`-subspace
{forward_lean}`TauCeti.CuspForm.definedOver K N k` of $`S_k(\Gamma_1(N))`. This file proves that
these subspaces are a rational structure on $`S_k(\Gamma_1(N))`, compatible with the diamond and
Hecke operators, in every weight: Deligne–Serre's rational descent (§2.6), here without arithmetic
models.

Everything rests on the Galois conjugates of cusp forms on $`\Gamma_1(N)`: for every automorphism
$`\tau` of $`\mathbb{C}`, applying $`\tau` to the coefficients of all diamond translates of a cusp
form gives those of another cusp form ({name}`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`),
obtained through the function field of $`X(N)` rather than by applying the discontinuous $`\tau` to
a holomorphic function.

* *Diamond stability.* If $`f` is defined over $`K` and $`\tau` fixes $`K`, the conjugate of $`f` by
  $`\tau` has the $`q`-expansion of $`f`, so it is $`f`; hence $`\tau` fixes the coefficients of
  every diamond translate $`\langle d\rangle f`, and these lie in $`K` since $`K` is the fixed field
  of its automorphism group in $`\mathbb{C}`. So the condition at $`\infty` is also a condition on
  all diamond translates ({forward}`TauCeti.CuspForm.mem_definedOver_iff_mem_diamondIntegral`), and
  the Hecke recurrence then gives stability under $`T_p` at every prime $`p`, including $`U_p` for
  $`p \mid N`.
* *A rational basis.* The conjugates make the space of $`q`-expansions stable under the
  coefficientwise action of $`\operatorname{Aut}(\mathbb{C})`, so $`S_k(\Gamma_1(N))` has a basis of
  forms with rational coefficients ({forward}`TauCeti.CuspForm.exists_basis_mem_definedOver_bot`).
* *Descent.* In a basis made of forms defined over $`K`, such as the rational basis, a form defined
  over $`K` has coordinates in $`K`: conjugating the coordinates by $`\tau` fixing $`K` conjugates
  the $`q`-expansion, which is fixed. So such a basis is a $`K`-basis of the forms defined over $`K`
  ({forward}`TauCeti.CuspForm.basisDefinedOver`). For $`K \subseteq L` the forms defined over $`K`
  span those defined over $`L` ({forward}`TauCeti.CuspForm.span_definedOver_of_le`). They form a
  full $`K`-lattice in $`S_k(\Gamma_1(N))`, so $`K`-linearly independent forms defined over $`K`
  stay linearly independent over $`\mathbb{C}`, and the inclusion is the base change
  $`\mathbb{C} \otimes_K S_k(\Gamma_1(N); K) \cong S_k(\Gamma_1(N))`
  ({forward}`TauCeti.CuspForm.isBaseChange_definedOver`). For $`K = \mathbb{Q}` this says that the
  cusp forms with rational coefficients span $`S_k(\Gamma_1(N))`
  ({forward}`TauCeti.CuspForm.span_setOf_forall_exists_ratCast_eq_eq_top`).

## Main definitions

* {forward_lean}`TauCeti.CuspForm.definedOver K N k`: the cusp forms on $`\Gamma_1(N)` of weight
  $`k` with $`q`-expansion coefficients at $`\infty` in $`K`, as a $`K`-subspace of
  $`S_k(\Gamma_1(N))`.
* {forward}`TauCeti.CuspForm.basisDefinedOver` applied to $`K`, $`b` and the hypothesis $`hb`: a
  basis $`b` of $`S_k(\Gamma_1(N))` made of forms defined over $`K`, as a $`K`-basis of
  {forward_lean (ns := TauCeti.CuspForm)}`definedOver K N k`, with the coordinates of $`b`
  ({forward}`Module.Basis.basisDefinedOver_repr_apply`).

## Main results

* {forward}`TauCeti.CuspForm.diamondOpCusp_mem_definedOver`,
  {forward}`TauCeti.CuspForm.heckeTCuspNat_mem_definedOver`: stability under the diamond operators
  and under $`T_p` at every prime $`p`.
* {forward}`TauCeti.CuspForm.mem_definedOver_iff_mem_diamondIntegral`: a form is defined over $`K`
  if and only if all its diamond translates are.
* {forward}`TauCeti.CuspForm.exists_basis_mem_definedOver_bot`: a basis of forms with rational
  coefficients.
* {forward}`Module.Basis.repr_mem_of_mem_definedOver`, {forward}`Module.Basis.definedOver_eq_span`:
  in a basis made of forms defined over $`K`, the forms defined over $`K` are those with coordinates
  in $`K`.
* {forward}`TauCeti.CuspForm.span_definedOver_of_le`: for $`K \subseteq L`, the forms defined over
  $`K` span those defined over $`L` over $`L`.
* {forward}`TauCeti.CuspForm.instIsFullLatticeDefinedOver`,
  {forward}`TauCeti.CuspForm.isBaseChange_definedOver`,
  {forward}`TauCeti.CuspForm.finrank_definedOver`: the forms defined over $`K` are a $`K`-structure
  on $`S_k(\Gamma_1(N))`.
* {forward}`TauCeti.CuspForm.span_setOf_forall_exists_ratCast_eq_eq_top`: the cusp forms with
  rational $`q`-expansion span $`S_k(\Gamma_1(N))` over $`\mathbb{C}`.

## References

* P. Deligne and J.-P. Serre, _Formes modulaires de poids 1_, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.6.
* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton
  University Press, 1971, §6.2, for the action of $`\operatorname{Aut}(\mathbb{C})` on modular forms
  through their $`q`-expansions.
-/

public section

open Module Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm HeckeRing.GL2 UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.CuspForm

variable (K : IntermediateField ℚ ℂ) (N : ℕ) (k : ℤ)

/-- The cusp forms on $`\Gamma_1(N)` of weight {lean}`k` whose $`q`-expansion coefficients at
$`\infty` all lie in the subfield {lean}`K` of $`\mathbb{C}`: the cusp forms defined over {lean}`K`,
as a {lean}`K`-subspace of $`S_k(\Gamma_1(N))`. -/
noncomputable def definedOver : Submodule K (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  carrier := {f | ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ K}
  add_mem' {f g} hf hg n := by
    simpa [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map N)] using
      add_mem (hf n) (hg n)
  zero_mem' n := by simp [qExpansion_zero]
  smul_mem' c f hf n := by
    simpa [algebra_compatible_smul ℂ c f,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N)] using
      mul_mem c.property (hf n)

variable {K N k}

/-- Membership in {name}`definedOver`: every coefficient at $`\infty` lies in {lean}`K`. -/
@[simp]
theorem mem_definedOver_iff {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ definedOver K N k ↔ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ K :=
  Iff.rfl

/-- A form defined over {lean}`K` is defined over every larger field. -/
theorem mem_definedOver_of_le {L : IntermediateField ℚ ℂ} (h : K ≤ L)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ definedOver K N k) :
    f ∈ definedOver L N k :=
  fun n ↦ h (hf n)

/-- *Diamond stability.* The diamond translates of a cusp form defined over {lean}`K` are defined
over {lean}`K`. At level $`0` the diamond operators are $`\langle1\rangle = 1` and
$`\langle-1\rangle = (-1)^k`. -/
theorem diamondOpCusp_mem_definedOver (d : (ZMod N)ˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ definedOver K N k) : diamondOpCusp k d f ∈ definedOver K N k := by
  rcases eq_zero_or_neZero N with rfl | _
  · obtain rfl | rfl : d = 1 ∨ d = -1 := Int.units_eq_one_or d
    · simpa using hf
    · rw [diamondOpCusp_neg_one]
      simpa [algebra_compatible_smul ℂ] using
        (definedOver K 0 k).smul_mem (⟨(-1) ^ k, zpow_mem (neg_mem (one_mem K)) k⟩ : K) hf
  -- an automorphism `τ` of `ℂ` fixing `K` sends `f` to a conjugate with the `q`-expansion of `f`,
  -- hence to `f`, so it fixes the coefficients of every diamond translate of `f`
  intro n
  suffices h : (qExpansion 1 (diamondOpCusp k d f)).coeff n ∈ Set.range (algebraMap K ℂ) by
    simpa using h
  refine (IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
  obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f τ.toRingEquiv
  obtain rfl : g = f := CuspForm.qExpansion_injective one_pos
    (one_mem_strictPeriods_Gamma1_map N) <| by
      refine (qExpansion_eq_map_of_diamondOpCusp_eq_map hg).trans (PowerSeries.ext fun m ↦ ?_)
      rw [PowerSeries.coeff_map]
      exact τ.commutes ⟨_, hf m⟩
  simpa using congrArg (PowerSeries.coeff n) (hg d).symm

/-- A cusp form is defined over {lean}`K` if and only if all its diamond translates have their
coefficients at $`\infty` in {lean}`K`. -/
theorem mem_definedOver_iff_mem_diamondIntegral {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ definedOver K N k ↔ f ∈ diamondIntegral K.toSubfield.toSubring N k := by
  constructor
  · intro hf
    refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
    rw [Subfield.mem_toSubring, IntermediateField.mem_toSubfield]
    exact mem_definedOver_iff.mp (diamondOpCusp_mem_definedOver d hf) n
  · intro hf
    refine mem_definedOver_iff.mpr fun n ↦ ?_
    have hn := qExpansion_coeff_mem_of_mem_diamondIntegral hf n
    rwa [Subfield.mem_toSubring, IntermediateField.mem_toSubfield] at hn

/-- A multiple of a nonzero cusp form defined over {lean}`K` descends to {lean}`K` exactly when its
scalar belongs to {lean}`K`. -/
@[simp high]
theorem smul_mem_definedOver_iff {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} {c : ℂ}
    (hf : f ∈ definedOver K N k) (hf₀ : f ≠ 0) : c • f ∈ definedOver K N k ↔ c ∈ K := by
  have hq : qExpansion 1 f ≠ 0 := fun h ↦ hf₀ <|
    CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N)
      (by simpa [qExpansion_zero] using h)
  obtain ⟨n, hn⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hq
  rw [mem_definedOver_iff_mem_diamondIntegral]
  suffices h₁ : (1 : ℂ) ∈ Submodule.span K.toSubfield.toSubring (Set.range
      fun p : (ZMod N)ˣ × ℕ ↦ (qExpansion 1 (diamondOpCusp k p.1 f)).coeff p.2) by
    refine (smul_mem_diamondIntegral_iff_of_one_mem_span
      (mem_definedOver_iff_mem_diamondIntegral.mp hf) h₁).trans ?_
    rw [Subfield.mem_toSubring, IntermediateField.mem_toSubfield]
  let a : K.toSubfield.toSubring := ⟨(qExpansion 1 f).coeff n, by
    rw [Subfield.mem_toSubring, IntermediateField.mem_toSubfield]
    exact mem_definedOver_iff.mp hf n⟩
  -- The subfield and its underlying subring have the same multiplicative monoid.
  have ha : IsUnit a := IsUnit.mk0 (G₀ := K.toSubfield) a fun he ↦ hn (congrArg Subtype.val he)
  have hgen := Submodule.subset_span (R := K.toSubfield.toSubring)
    (s := Set.range fun p : (ZMod N)ˣ × ℕ ↦ (qExpansion 1 (diamondOpCusp k p.1 f)).coeff p.2)
    (Set.mem_range_self (1, n))
  rw [← Submodule.one_le, ← Submodule.span_singleton_algebraMap_of_isUnit ha,
    Submodule.span_singleton_le_iff_mem, Algebra.algebraMap_ofSubsemiring_apply]
  simpa using hgen

/-- *Descent of coordinates.* In a basis {lean}`b` of $`S_k(\Gamma_1(N))` made of forms defined over
{lean}`K`, a cusp form defined over {lean}`K` has all its coordinates in {lean}`K`. -/
theorem _root_.Module.Basis.repr_mem_of_mem_definedOver {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver K N k)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ definedOver K N k) (i : ι) :
    b.repr f i ∈ K := by
  -- an automorphism `τ` of `ℂ` fixing `K` fixes the coordinates of `f`: conjugating them by `τ`
  -- gives a form with the `q`-expansion of `f` conjugated by `τ`, which is that of `f`
  suffices h : b.repr f i ∈ Set.range (algebraMap K ℂ) by simpa using h
  refine (IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
  have hc (n : ℕ) (v : ι →₀ ℂ) : (qExpansion 1 (b.repr.symm v)).coeff n =
      v.sum fun j a ↦ a * (qExpansion 1 (b j)).coeff n := by
    simpa [Finsupp.linearCombination_apply] using Finsupp.apply_linearCombination ℂ
      (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) k n) b v
  -- `τ` fixes the coefficients of the forms defined over `K`, in particular those of the `b j`
  have hτ {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hg : g ∈ definedOver K N k) (n : ℕ) :
      τ ((qExpansion 1 g).coeff n) = (qExpansion 1 g).coeff n := by
    simpa using τ.commutes ⟨_, hg n⟩
  have hτb (j : ι) (n : ℕ) := hτ (hb j) n
  have hg : b.repr.symm ((b.repr f).mapRange τ τ.map_zero) = f :=
    CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N) <|
      PowerSeries.ext fun n ↦ by
        have hf' : (qExpansion 1 f).coeff n =
            (b.repr f).sum fun j a ↦ a * (qExpansion 1 (b j)).coeff n := by
          simpa using hc n (b.repr f)
        rw [hc, ← hτ hf n, hf']
        simp [Finsupp.sum_mapRange_index, map_finsuppSum, hτb]
  simpa using DFunLike.congr_fun (congrArg b.repr hg) i

/-- *Descent.* For a basis {lean}`b` of $`S_k(\Gamma_1(N))` made of forms defined over {lean}`K`,
the cusp forms defined over {lean}`K` are exactly the {lean}`K`-linear combinations of the $`b(i)`.
-/
theorem _root_.Module.Basis.definedOver_eq_span {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver K N k) :
    definedOver K N k = Submodule.span K (Set.range b) := by
  refine le_antisymm (fun f hf ↦ (b.mem_span_iff_repr_mem K f).mpr fun i ↦ ?_)
    (Submodule.span_le.mpr ?_)
  · simpa using b.repr_mem_of_mem_definedOver hb hf i
  · rintro _ ⟨i, rfl⟩
    exact hb i

variable (K) in
/-- A basis of $`S_k(\Gamma_1(N))` made of forms defined over {lean}`K`, as a {lean}`K`-basis of the
cusp forms defined over {lean}`K`. -/
noncomputable def basisDefinedOver {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver K N k) :
    Basis ι K (definedOver K N k) :=
  (b.restrictScalars K).map (LinearEquiv.ofEq _ _ (b.definedOver_eq_span hb).symm)

/-- The vectors of {lean}`basisDefinedOver K b hb` are those of {lean}`b`. -/
@[simp]
theorem _root_.Module.Basis.coe_basisDefinedOver_apply {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver K N k)
    (i : ι) : (basisDefinedOver K b hb i : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) = b i := by
  simp [basisDefinedOver]

/-- The coordinates of a form defined over {lean}`K` in {lean}`basisDefinedOver K b hb` are its
coordinates in {lean}`b`. -/
@[simp]
theorem _root_.Module.Basis.basisDefinedOver_repr_apply {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver K N k)
    (f : definedOver K N k) (i : ι) : ((basisDefinedOver K b hb).repr f i : ℂ) = b.repr f i := by
  rw [← IntermediateField.algebraMap_apply]
  simp [basisDefinedOver]

variable [NeZero N]

/-- *Hecke stability.* For a prime {lean}`p`, the Hecke operator $`T_p` maps the cusp forms defined
over {lean}`K` into themselves; when $`p \mid N` it is $`U_p`. There is no condition on the weight:
the factor $`p^{k - 1}` of the recurrence for the coefficients of $`T_p f` is rational for every
integer {lean}`k`. -/
theorem heckeTCuspNat_mem_definedOver {p : ℕ} (hp : p.Prime)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ definedOver K N k) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f ∈ definedOver K N k := fun n ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [heckeTCuspNat_def, qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp]
  refine add_mem (hf _) ?_
  split_ifs
  · refine mul_mem (zpow_mem (natCast_mem K p) _) ?_
    by_cases h : p.Coprime N
    · rw [diamondOpCuspNat_of_coprime k h]
      exact diamondOpCusp_mem_definedOver _ hf _
    · rw [diamondOpCuspNat_of_not_coprime k h, LinearMap.zero_apply]
      exact (definedOver K N k).zero_mem _
  · exact zero_mem K

variable (N k) in
/-- *A rational basis.* $`S_k(\Gamma_1(N))` has a basis, indexed by
$`\operatorname{Fin}(\operatorname{finrank}_{\mathbb{C}} S_k(\Gamma_1(N)))`, of cusp forms with
rational $`q`-expansion coefficients at $`\infty`. -/
theorem exists_basis_mem_definedOver_bot :
    ∃ b : Basis (Fin (finrank ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) ℂ
      (CuspForm ((Gamma1 N).map (mapGL ℝ)) k), ∀ i, b i ∈ definedOver ⊥ N k := by
  -- the `q`-expansion coefficients are coordinates whose image is stable under every
  -- automorphism of `ℂ` acting coefficientwise
  let φ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ℕ → ℂ :=
    LinearMap.pi fun n ↦ CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) k n
  obtain ⟨b, hb⟩ := φ.exists_basis_apply_mem_range_algebraMap (K := ℚ) fun τ f ↦ by
    obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f τ.toRingEquiv
    exact ⟨g, funext fun n ↦ by simp [φ, qExpansion_eq_map_of_diamondOpCusp_eq_map hg]⟩
  exact ⟨b, fun i n ↦ IntermediateField.mem_bot.mpr (by simpa [φ] using hb i n)⟩

/-- *Descent along an extension.* For subfields $`K \subseteq L` of $`\mathbb{C}`, the cusp forms
defined over {lean}`L` are the {lean}`L`-linear combinations of those defined over {lean}`K`. -/
theorem span_definedOver_of_le {L : IntermediateField ℚ ℂ} (h : K ≤ L) :
    Submodule.span L (definedOver K N k : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      definedOver L N k := by
  obtain ⟨b, hb⟩ := exists_basis_mem_definedOver_bot N k
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ mem_definedOver_of_le h hf) ?_
  rw [b.definedOver_eq_span (K := L) fun i ↦ mem_definedOver_of_le bot_le (hb i)]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ mem_definedOver_of_le bot_le (hb i))

/-- *The {lean}`K`-structure.* The cusp forms defined over {lean}`K` are a full {lean}`K`-lattice in
$`S_k(\Gamma_1(N))`: a finite-dimensional {lean}`K`-subspace spanning $`S_k(\Gamma_1(N))` over
$`\mathbb{C}` whose {lean}`K`-linearly independent families are linearly independent over
$`\mathbb{C}`. -/
instance instIsFullLatticeDefinedOver : (definedOver K N k).IsFullLattice ℂ := by
  obtain ⟨b, hb⟩ := exists_basis_mem_definedOver_bot N k
  rw [b.definedOver_eq_span fun i ↦ mem_definedOver_of_le bot_le (hb i)]
  infer_instance

/-- *Base change.* The inclusion of the cusp forms defined over {lean}`K` exhibits
$`S_k(\Gamma_1(N))` as their base change to $`\mathbb{C}`:
$`\mathbb{C} \otimes_K S_k(\Gamma_1(N); K) \cong S_k(\Gamma_1(N))`. -/
theorem isBaseChange_definedOver : IsBaseChange ℂ (definedOver K N k).subtype :=
  Submodule.isBaseChange_subtype _

/-- The cusp forms defined over {lean}`K` have dimension over {lean}`K` the dimension of
$`S_k(\Gamma_1(N))`. -/
theorem finrank_definedOver :
    finrank K (definedOver K N k) = finrank ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.IsFullLattice.finrank_eq ℂ _

/-- The cusp forms defined over {lean}`K` span $`S_k(\Gamma_1(N))` over $`\mathbb{C}`. -/
theorem span_definedOver_eq_top :
    Submodule.span ℂ (definedOver K N k : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) = ⊤ :=
  Submodule.IsFullLattice.span_eq_top

variable (N k) in
/-- *Rational spanning.* The cusp forms on $`\Gamma_1(N)` with rational $`q`-expansion coefficients
at $`\infty` span $`S_k(\Gamma_1(N))` over $`\mathbb{C}`. -/
theorem span_setOf_forall_exists_ratCast_eq_eq_top :
    Submodule.span ℂ {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤ := by
  convert span_definedOver_eq_top (K := ⊥) (N := N) (k := k) using 2
  ext f
  simp [IntermediateField.mem_bot]

end TauCeti.CuspForm
