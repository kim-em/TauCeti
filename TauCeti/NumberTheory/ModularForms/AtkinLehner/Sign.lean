/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.OldSpace
public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Hecke
import TauCeti.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.ModularForms.Petersson.AtkinLehner
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Lehner signs of a newform of trivial nebentypus

For a newform $`f` of level $`N`, weight $`k` and trivial nebentypus and an exact divisor
$`Q \parallel N`, the normalized Atkin–Lehner operator $`\mathcal{W}_Q` on $`S_k(\Gamma_0(N))`
satisfies $`\mathcal{W}_Q f = \varepsilon_Q(f) \cdot f` for a sign
$`\varepsilon_Q(f) \in \{1, -1\}`, the *Atkin–Lehner sign* (or Atkin–Lehner eigenvalue) of $`f` at
$`Q`. The signs are multiplicative on coprime exact divisors, $`\varepsilon_1(f) = 1`, and
$`\varepsilon_N(f)` is the Fricke sign of $`f`, so that the signs at the maximal prime powers
$`p^v_p(N)` of $`N` multiply to the Fricke eigenvalue. The functional-equation sign of $`L(s, f)` is
$`i^k \cdot \varepsilon_N(f)`.

The argument is the one that gives the Fricke sign, run on the $`\Gamma_0(N)` carrier the
Atkin–Lehner operators live on.

* $`\mathcal{W}_Q` preserves the new subspace at trivial nebentypus. It preserves the old subspace
  ({name}`TauCeti.Nat.IsExactDivisor.restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOld`)
  and is Petersson self-adjoint on $`S_k(\Gamma_0(N))`. Newness of a form of trivial nebentypus is
  tested against the old forms of trivial nebentypus alone, and the Petersson product of two such
  forms at level $`\Gamma_1(N)` is a fixed positive multiple of their product at level
  $`\Gamma_0(N)` ({name}`CuspForm.peterssonInnerCosets_restrict_restrict`), so the two pairings
  detect the same orthogonality.
* On $`S_k(N, 1)` the operator $`\mathcal{W}_Q` commutes with the Hecke operators $`T_n` for $`n`
  prime to $`Q`: it commutes with the action of every double coset of determinant prime to $`Q`
  ({name}`TauCeti.commute_atkinLehnerOperatorCusp_heckeSlashGamma0CuspFormEnd`), and those $`T_n`
  lie in the subring such cosets generate
  ({name}`HeckeRing.GL2.commute_map_heckeTCompositeGamma0_of_forall_coprimeDetCoset`).
* Multiplicity one, in the form
  {name}`HeckeRing.GL2.exists_eq_smul_of_commute_heckeRingHomCusp_of_mem_cuspFormsNew` for a
  commuting involution: $`\mathcal{W}_Q f` is a good Hecke eigenvector in the new part with the
  eigenvalues of $`f`, hence a multiple $`\varepsilon \cdot f`, and
  $`\mathcal{W}_Q \circ \mathcal{W}_Q = 1` forces $`\varepsilon^2 = 1`.

For general nebentypus $`\chi`, the operator $`W_Q` conjugates only the $`Q`-part of the character,
so it need not preserve $`S_k(N, \chi)`. The sign statement proved here treats trivial nebentypus.

## Main definitions

* {forward}`TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerCharCuspOneEnd`: $`\mathcal{W}_Q` on the
  trivial-nebentypus space $`S_k(N, 1)`, transported from $`S_k(\Gamma_0(N))`.
* {forward}`HeckeRing.GL2.Newform.toCuspFormGamma0`: a newform of trivial nebentypus, as a cusp form
  on $`\Gamma_0(N)`.
* {forward}`HeckeRing.GL2.Newform.atkinLehnerSign`: the Atkin–Lehner sign $`\varepsilon_Q(f)` of a
  newform of trivial nebentypus.

## Main results

* {forward}`TauCeti.Nat.IsExactDivisor.restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNew`:
  $`\mathcal{W}_Q` preserves the new subspace at trivial nebentypus.
* {forward (full := TauCeti.Nat.IsExactDivisor.commute_normalizedAtkinLehnerCharCuspOneEnd_heckeRingHomCuspCharSpace)}`commute_normalizedAtkinLehnerCharCuspOneEnd_heckeRingHomCuspCharSpace`
  (in the namespace {name}`TauCeti.Nat.IsExactDivisor`): on $`S_k(N, 1)`, $`\mathcal{W}_Q` commutes
  with $`T_n` for every $`n` prime to $`Q`.
* {forward (full := TauCeti.Nat.IsExactDivisor.exists_normalizedAtkinLehnerOperatorCusp_eq_smul_of_mem_cuspFormsNew)}`exists_normalizedAtkinLehnerOperatorCusp_eq_smul_of_mem_cuspFormsNew`
  (same namespace): a nonzero form in the new part of $`S_k(N, 1)` that is an eigenvector of every
  good $`T_p` satisfies $`\mathcal{W}_Q f = \varepsilon \cdot f` with $`\varepsilon = 1` or
  $`\varepsilon = -1`.
* {forward (full := HeckeRing.GL2.Newform.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul)}`normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul`
  and
  {forward (full := HeckeRing.GL2.Newform.atkinLehnerSign_eq_one_or_neg_one)}`atkinLehnerSign_eq_one_or_neg_one`
  (in the namespace {name}`HeckeRing.GL2.Newform`): the eigenvalue equation and the sign law of
  $`\varepsilon_Q(f)`.
* {forward}`HeckeRing.GL2.Newform.atkinLehnerSign_mul`,
  {forward}`HeckeRing.GL2.Newform.atkinLehnerSign_self`,
  {forward}`HeckeRing.GL2.Newform.prod_atkinLehnerSign_primePow_eq_frickeSign`: the signs are
  multiplicative on coprime exact divisors, $`\varepsilon_N(f)` is the Fricke sign, and the signs at
  the maximal prime powers of $`N` multiply to it.

## References

* A. O. L. Atkin and J. Lehner, _Hecke operators on $`\Gamma_0(m)`_, Math. Ann. 185 (1970), 134–160.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], Theorem 4.6.15.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.10.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GLn
  HeckeRing.GL2

open scoped MatrixGroups ModularForm TauCeti.ExactDivisor

namespace TauCeti

variable {N Q R : ℕ} [NeZero N] {k : ℤ}

namespace Nat.IsExactDivisor

/-! ### $`\mathcal{W}_Q` preserves the new subspace at trivial nebentypus -/

/-- *The normalized Atkin–Lehner operator preserves the new subspace at trivial nebentypus.* For a
cusp form {lean}`f` on $`\Gamma_0(N)` whose restriction to $`\Gamma_1(N)` is new, the restriction of
$`\mathcal{W}_Q f` is again new, for every exact divisor {lean}`Q ∥ N`. -/
theorem restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNew (h : Q ∥ N)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f ∈ cuspFormsNew N k) :
    CuspForm.restrict (Gamma1_map_le_Gamma0_map N) (h.normalizedAtkinLehnerOperatorCusp k f) ∈
      cuspFormsNew N k := by
  -- newness of a form of trivial nebentypus is orthogonality to the old forms of trivial
  -- nebentypus
  rw [mem_cuspFormsNew_iff_of_mem_cuspFormCharSpace (restrict_mem_cuspFormCharSpace_one _),
    CuspForm.mem_peterssonOrthogonal_iff]
  rintro G ⟨hGold, hG⟩
  -- an old form of trivial nebentypus is the restriction of a cusp form `g` on `Γ₀(N)`
  rw [cuspFormCharSpace_one_eq_range] at hG
  obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hG
  rw [CuspForm.restrictₗ_apply] at hGold ⊢
  -- the `Γ₁(N)`-Petersson product of two such restrictions is a multiple of the `Γ₀(N)`-one, for
  -- which `𝒲_Q` is self-adjoint and preserves oldness
  rw [CuspForm.peterssonInnerCosets_restrict_restrict,
    ← h.peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp_left,
    ← CuspForm.peterssonInnerCosets_restrict_restrict (Gamma1_map_le_Gamma0_map N)]
  rw [cuspFormsNew_def] at hf
  exact CuspForm.mem_peterssonOrthogonal_iff.mp hf _
    (h.restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsOld hGold)

/-! ### $`\mathcal{W}_Q` on $`S_k(N, 1)` and its commutation with the good Hecke operators -/

/-- *The normalized Atkin–Lehner operator on the trivial-nebentypus space* $`S_k(N, 1)`: the
operator $`\mathcal{W}_Q` of $`S_k(\Gamma_0(N))`, transported along the identification
$`\operatorname{cuspFormCharSpaceOneEquiv} : S_k(N, 1) \simeq S_k(\Gamma_0(N))`. -/
noncomputable def normalizedAtkinLehnerCharCuspOneEnd (h : Q ∥ N) (k : ℤ) :
    Module.End ℂ (cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) :=
  (cuspFormCharSpaceOneEquiv N k).symm.conj (h.normalizedAtkinLehnerOperatorCusp k)

/-- Defining equation for the sealed {name}`normalizedAtkinLehnerCharCuspOneEnd`: it is the
conjugate of $`\mathcal{W}_Q` by the identification $`S_k(N, 1) \simeq S_k(\Gamma_0(N))`. -/
theorem normalizedAtkinLehnerCharCuspOneEnd_def (h : Q ∥ N) (k : ℤ) :
    h.normalizedAtkinLehnerCharCuspOneEnd k =
      (cuspFormCharSpaceOneEquiv N k).symm.conj (h.normalizedAtkinLehnerOperatorCusp k) := (rfl)

/-- {name}`normalizedAtkinLehnerCharCuspOneEnd` moves a form to $`S_k(\Gamma_0(N))`, applies
$`\mathcal{W}_Q` and moves back. -/
@[simp]
theorem normalizedAtkinLehnerCharCuspOneEnd_apply (h : Q ∥ N) (k : ℤ)
    (f : cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) :
    h.normalizedAtkinLehnerCharCuspOneEnd k f = (cuspFormCharSpaceOneEquiv N k).symm
      (h.normalizedAtkinLehnerOperatorCusp k (cuspFormCharSpaceOneEquiv N k f)) := by
  rw [normalizedAtkinLehnerCharCuspOneEnd_def, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm]

/-- Read on $`S_k(\Gamma_0(N))`, {name}`normalizedAtkinLehnerCharCuspOneEnd` is $`\mathcal{W}_Q`.
Not a simp lemma: {tactic}`simp` derives it from {name}`normalizedAtkinLehnerCharCuspOneEnd_apply`.
-/
theorem cuspFormCharSpaceOneEquiv_normalizedAtkinLehnerCharCuspOneEnd_apply (h : Q ∥ N) (k : ℤ)
    (f : cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) :
    cuspFormCharSpaceOneEquiv N k (h.normalizedAtkinLehnerCharCuspOneEnd k f) =
      h.normalizedAtkinLehnerOperatorCusp k (cuspFormCharSpaceOneEquiv N k f) := by
  rw [normalizedAtkinLehnerCharCuspOneEnd_apply, LinearEquiv.apply_symm_apply]

/-- On underlying cusp forms of level $`\Gamma_1(N)`, {name}`normalizedAtkinLehnerCharCuspOneEnd` is
the restriction of $`\mathcal{W}_Q` applied on $`S_k(\Gamma_0(N))`. Not a simp lemma: {tactic}`simp`
derives it from {name}`normalizedAtkinLehnerCharCuspOneEnd_apply`. -/
theorem coe_normalizedAtkinLehnerCharCuspOneEnd_apply (h : Q ∥ N) (k : ℤ)
    (f : cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) :
    ((h.normalizedAtkinLehnerCharCuspOneEnd k f : cuspFormCharSpace k 1) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N)
        (h.normalizedAtkinLehnerOperatorCusp k (cuspFormCharSpaceOneEquiv N k f)) := by
  rw [normalizedAtkinLehnerCharCuspOneEnd_apply, coe_cuspFormCharSpaceOneEquiv_symm_apply]

/-- $`\mathcal{W}_Q` commutes with the Hecke action of a single double coset of determinant prime to
{lean}`Q` on $`S_k(N, 1)`: the $`\Gamma_0(N)` commutation, read through
$`S_k(N, 1) \simeq S_k(\Gamma_0(N))`. -/
private lemma commute_normalizedAtkinLehnerCharCuspOneEnd_single (h : Q ∥ N)
    {D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))}
    (hD : CoprimeDetCoset N Q D) (c : ℤ) :
    Commute (h.normalizedAtkinLehnerCharCuspOneEnd k)
      (heckeRingHomCuspCharSpace k 1 (HeckeCosetModule.single ℤ D c)) := by
  refine LinearMap.ext fun f ↦ ?_
  -- the `Γ₀(N)` commutation, on the underlying function of `f`
  have hΓ₀ := congrArg DFunLike.coe (LinearMap.congr_fun
    (h.commute_normalizedAtkinLehnerOperatorCusp_heckeSlashGamma0CuspFormEnd hD).eq
    (cuspFormCharSpaceOneEquiv N k f))
  simp only [mul_apply_eq_comp, coe_normalizedAtkinLehnerOperatorCusp,
    coe_heckeSlashGamma0CuspFormEnd, coe_cuspFormCharSpaceOneEquiv_apply] at hΓ₀
  have key : h.normalizedAtkinLehnerCharCuspOneEnd k (twistedHeckeSlashCuspFormCharEnd k 1 D f) =
      twistedHeckeSlashCuspFormCharEnd k 1 D (h.normalizedAtkinLehnerCharCuspOneEnd k f) := by
    refine Subtype.ext (DFunLike.coe_injective ?_)
    simp only [coe_normalizedAtkinLehnerCharCuspOneEnd_apply, CuspForm.coe_restrict,
      coe_normalizedAtkinLehnerOperatorCusp, coe_cuspFormCharSpaceOneEquiv_apply,
      coe_twistedHeckeSlashCuspFormCharEnd, twistedHeckeSlashSum_eq_heckeSlashSum]
    exact hΓ₀
  simp [key]

/-- *The normalized Atkin–Lehner operator commutes with the Hecke operators away from {lean}`Q` on
$`S_k(N, 1)`*: for {lean}`n` prime to {lean}`Q`, $`\mathcal{W}_Q T_n = T_n \mathcal{W}_Q`. Such
$`T_n` lie in the subring generated by the double cosets of determinant prime to {lean}`Q`, each of
which commutes with $`\mathcal{W}_Q`. In particular $`\mathcal{W}_Q` commutes with every good Hecke
operator, {lean}`n` prime to {lean}`N`. -/
theorem commute_normalizedAtkinLehnerCharCuspOneEnd_heckeRingHomCuspCharSpace (h : Q ∥ N)
    {n : ℕ} (hn : Nat.Coprime n Q) :
    Commute (h.normalizedAtkinLehnerCharCuspOneEnd k)
      (heckeRingHomCuspCharSpace k 1 (heckeTCompositeGamma0 N n)) :=
  commute_map_heckeTCompositeGamma0_of_forall_coprimeDetCoset N _ hn fun _ hD ↦
    h.commute_normalizedAtkinLehnerCharCuspOneEnd_single hD 1

/-! ### The Atkin–Lehner sign -/

/-- *The Atkin–Lehner sign*: a nonzero cusp form in the new part of $`S_k(N, 1)` that is an
eigenvector of $`T_p` at every prime $`p \nmid N` is, read on $`S_k(\Gamma_0(N))`, an eigenvector of
the normalized Atkin–Lehner operator $`\mathcal{W}_Q`, with eigenvalue $`1` or $`-1`. -/
theorem exists_normalizedAtkinLehnerOperatorCusp_eq_smul_of_mem_cuspFormsNew (h : Q ∥ N)
    {f : cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)}
    (ha : ∀ p : ℕ, p.Prime → Nat.Coprime p N → ∃ c : ℂ,
      heckeRingHomCuspCharSpace k 1 (heckeTCompositeGamma0 N p) f = c • f)
    (hf : (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ cuspFormsNew N k)
    (hf0 : (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ≠ 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      h.normalizedAtkinLehnerOperatorCusp k (cuspFormCharSpaceOneEquiv N k f) =
        ε • cuspFormCharSpaceOneEquiv N k f := by
  -- `𝒲_Q ∘ 𝒲_Q = 1`, read on `S_k(N, 1)`
  have hWW : h.normalizedAtkinLehnerCharCuspOneEnd k (h.normalizedAtkinLehnerCharCuspOneEnd k f) =
      f := by
    rw [normalizedAtkinLehnerCharCuspOneEnd_apply, normalizedAtkinLehnerCharCuspOneEnd_apply,
      LinearEquiv.apply_symm_apply,
      h.normalizedAtkinLehnerOperatorCusp_normalizedAtkinLehnerOperatorCusp_self k,
      LinearEquiv.symm_apply_apply]
  -- `𝒲_Q` preserves the new part of `S_k(N, 1)`, since restriction to `Γ₁(N)` inverts the
  -- identification `S_k(N, 1) ≃ S_k(Γ₀(N))` on underlying forms
  have hnew (g : cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ))
      (hg : (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ cuspFormsNew N k) :
      ((h.normalizedAtkinLehnerCharCuspOneEnd k g : cuspFormCharSpace k 1) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ cuspFormsNew N k := by
    rw [coe_normalizedAtkinLehnerCharCuspOneEnd_apply]
    refine h.restrict_normalizedAtkinLehnerOperatorCusp_mem_cuspFormsNew ?_
    rwa [← coe_cuspFormCharSpaceOneEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  -- so the multiplicity-one step for a commuting involution applies to `𝒲_Q` on `S_k(N, 1)`
  obtain ⟨ε, hε, hWf⟩ := exists_eq_smul_of_commute_heckeRingHomCusp_of_mem_cuspFormsNew
    (fun _ _ hpN ↦ h.commute_normalizedAtkinLehnerCharCuspOneEnd_heckeRingHomCuspCharSpace
      (hpN.coprime_dvd_right h.dvd))
    hnew ha hf hf0 hWW
  refine ⟨ε, hε, ?_⟩
  rw [← cuspFormCharSpaceOneEquiv_normalizedAtkinLehnerCharCuspOneEnd_apply, hWf, map_smul]

end Nat.IsExactDivisor

end TauCeti

namespace HeckeRing.GL2

open TauCeti

variable {N Q R : ℕ} [NeZero N] {k : ℤ}

namespace Newform

/-! ### A newform of trivial nebentypus on $`\Gamma_0(N)` -/

/-- *A newform of trivial nebentypus, as a cusp form on $`\Gamma_0(N)`*: the same function on
$`\mathbb{H}`, re-read as a form for the bare group $`\Gamma_0(N)` under the identification
$`S_k(N, 1) \simeq S_k(\Gamma_0(N))`. This is the carrier on which the Atkin–Lehner operators act.
-/
noncomputable def toCuspFormGamma0 (f : Newform N k) (hχ : f.χ = 1) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k :=
  cuspFormCharSpaceOneEquiv N k ⟨f.toCuspForm, hχ ▸ f.mem_charSpace⟩

/-- {name}`toCuspFormGamma0` does not change the underlying function on $`\mathbb{H}`. -/
@[simp]
theorem coe_toCuspFormGamma0 (f : Newform N k) (hχ : f.χ = 1) :
    ⇑(f.toCuspFormGamma0 hχ) = ⇑f.toCuspForm :=
  coe_cuspFormCharSpaceOneEquiv_apply _

/-- Restricting {name}`toCuspFormGamma0` back to $`\Gamma_1(N)` recovers the newform. -/
@[simp]
theorem restrict_toCuspFormGamma0 (f : Newform N k) (hχ : f.χ = 1) :
    CuspForm.restrict (Gamma1_map_le_Gamma0_map N) (f.toCuspFormGamma0 hχ) = f.toCuspForm :=
  CuspForm.ext fun τ ↦ by simp [CuspForm.coe_restrict]

/-- A newform of trivial nebentypus is nonzero on $`\Gamma_0(N)`. -/
theorem toCuspFormGamma0_ne_zero (f : Newform N k) (hχ : f.χ = 1) :
    f.toCuspFormGamma0 hχ ≠ 0 := fun h0 ↦
  f.ne_zero (DFunLike.coe_injective (by rw [← f.coe_toCuspFormGamma0 hχ, h0]; rfl))

/-! ### The Atkin–Lehner signs -/

/-- *The Atkin–Lehner sign of a newform of trivial nebentypus exists*:
$`\mathcal{W}_Q f = \varepsilon \cdot f` with $`\varepsilon = 1` or $`\varepsilon = -1`, for every
exact divisor {lean}`Q ∥ N`. -/
theorem exists_normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_smul (f : Newform N k)
    (hχ : f.χ = 1) (h : Q ∥ N) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      h.normalizedAtkinLehnerOperatorCusp k (f.toCuspFormGamma0 hχ) =
        ε • f.toCuspFormGamma0 hχ := by
  revert hχ
  obtain ⟨⟨F, χ, hmem, a, heig, hne⟩, hnew, hnorm⟩ := f
  intro hχ
  obtain rfl : χ = 1 := hχ
  exact h.exists_normalizedAtkinLehnerOperatorCusp_eq_smul_of_mem_cuspFormsNew (f := ⟨F, hmem⟩)
    (fun p hp hpN ↦ ⟨a ⟨p, hp.pos⟩ hpN, heig ⟨p, hp.pos⟩ hpN⟩) hnew hne

/-- *The Atkin–Lehner sign* $`\varepsilon_Q(f)` of a newform of trivial nebentypus at an exact
divisor {lean}`Q ∥ N`: the eigenvalue of the normalized Atkin–Lehner operator $`\mathcal{W}_Q` on
{lean}`f`. -/
noncomputable def atkinLehnerSign (f : Newform N k) (hχ : f.χ = 1) (h : Q ∥ N) : ℂ :=
  (f.exists_normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_smul hχ h).choose

/-- The normalized Atkin–Lehner operator acts on a trivial-nebentypus newform by its
Atkin–Lehner sign. -/
theorem normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul
    (f : Newform N k) (hχ : f.χ = 1) (h : Q ∥ N) :
    h.normalizedAtkinLehnerOperatorCusp k (f.toCuspFormGamma0 hχ) =
      f.atkinLehnerSign hχ h • f.toCuspFormGamma0 hχ :=
  (f.exists_normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_smul hχ h).choose_spec.2

/-- The Atkin–Lehner sign of a trivial-nebentypus newform is $`1` or $`-1`. -/
theorem atkinLehnerSign_eq_one_or_neg_one (f : Newform N k) (hχ : f.χ = 1) (h : Q ∥ N) :
    f.atkinLehnerSign hχ h = 1 ∨ f.atkinLehnerSign hχ h = -1 :=
  (f.exists_normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_smul hχ h).choose_spec.1

/-- A scalar satisfying the normalized Atkin–Lehner eigenvalue equation is the Atkin–Lehner
sign. -/
theorem atkinLehnerSign_eq_of_normalizedAtkinLehnerOperatorCusp_eq_smul (f : Newform N k)
    (hχ : f.χ = 1) (h : Q ∥ N) {ε : ℂ}
    (hε : h.normalizedAtkinLehnerOperatorCusp k (f.toCuspFormGamma0 hχ) =
      ε • f.toCuspFormGamma0 hχ) :
    f.atkinLehnerSign hχ h = ε :=
  smul_left_injective ℂ (f.toCuspFormGamma0_ne_zero hχ)
    ((f.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hχ h).symm.trans
      hε)

/-- The Atkin–Lehner sign depends only on the divisor, not on the proof that it is exact. -/
theorem atkinLehnerSign_congr (f : Newform N k) (hχ : f.χ = 1) {Q' : ℕ} (h : Q ∥ N)
    (h' : Q' ∥ N) (e : Q = Q') : f.atkinLehnerSign hχ h = f.atkinLehnerSign hχ h' := by
  subst e
  rfl

/-- *The sign at $`Q = 1` is $`1`*, $`\mathcal{W}_1` being the identity. -/
@[simp]
theorem atkinLehnerSign_one (f : Newform N k) (hχ : f.χ = 1) (h : 1 ∥ N) :
    f.atkinLehnerSign hχ h = 1 :=
  f.atkinLehnerSign_eq_of_normalizedAtkinLehnerOperatorCusp_eq_smul hχ h
    (by rw [h.normalizedAtkinLehnerOperatorCusp_one, one_smul])

/-- *The signs are multiplicative on coprime exact divisors*:
$`\varepsilon_{Q R}(f) = \varepsilon_Q(f) \varepsilon_R(f)` when {lean}`Q` and {lean}`R` are
coprime, since $`\mathcal{W}_R \circ \mathcal{W}_Q = \mathcal{W}_{Q R}`. -/
theorem atkinLehnerSign_mul (f : Newform N k) (hχ : f.χ = 1) (hQ : Q ∥ N) (hR : R ∥ N)
    (hQR : Nat.Coprime Q R) :
    f.atkinLehnerSign hχ (hQ.mul hR hQR) = f.atkinLehnerSign hχ hQ * f.atkinLehnerSign hχ hR := by
  refine f.atkinLehnerSign_eq_of_normalizedAtkinLehnerOperatorCusp_eq_smul hχ _ ?_
  rw [← hQ.normalizedAtkinLehnerOperatorCusp_normalizedAtkinLehnerOperatorCusp_of_coprime hR hQR,
    f.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hχ hQ, map_smul,
    f.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hχ hR, smul_smul,
    mul_comm]

/-- *The sign at $`Q = N` is the Fricke sign*: $`\mathcal{W}_N` is the normalized Fricke operator,
read on $`\Gamma_0(N)`. -/
@[simp]
theorem atkinLehnerSign_self (f : Newform N k) (hχ : f.χ = 1) (h : N ∥ N) :
    f.atkinLehnerSign hχ h = f.frickeSign hχ := by
  refine f.atkinLehnerSign_eq_of_normalizedAtkinLehnerOperatorCusp_eq_smul hχ h
    (DFunLike.coe_injective ?_)
  rw [h.coe_normalizedAtkinLehnerOperatorCusp_self, coe_toCuspFormGamma0,
    ← coe_normalizedFrickeOperatorCusp, f.normalizedFrickeOperatorCusp_eq_frickeSign_smul hχ]
  simp

/-- *The sign at an exact divisor is the product of the signs at its maximal prime powers*:
$`\varepsilon_{\prod_{p \in s} p^{v_p(N)}}(f) = \prod_{p \in s} \varepsilon_{p^{v_p(N)}}(f)` for
every finite set {lean}`s` of naturals; an index outside {lean}`N.primeFactors` has exponent $`0`
and contributes $`\varepsilon_1(f) = 1`. -/
theorem atkinLehnerSign_prodPrimePow (f : Newform N k) (hχ : f.χ = 1) (s : Finset ℕ) :
    f.atkinLehnerSign hχ (TauCeti.Nat.isExactDivisor_prodPrimePow (s := s)) =
      ∏ p ∈ s, f.atkinLehnerSign hχ (TauCeti.Nat.isExactDivisor_primePow (p := p)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, f.atkinLehnerSign_congr hχ _ TauCeti.Nat.isExactDivisor_one
      TauCeti.Nat.prodPrimePow_empty, atkinLehnerSign_one]
  | insert p s hps ih =>
    rw [Finset.prod_insert hps, ← ih,
      ← f.atkinLehnerSign_mul hχ (TauCeti.Nat.isExactDivisor_primePow (p := p))
        TauCeti.Nat.isExactDivisor_prodPrimePow (TauCeti.Nat.coprime_primePow_prodPrimePow hps)]
    exact f.atkinLehnerSign_congr hχ _ _ (TauCeti.Nat.prodPrimePow_insert hps)

/-- *The Atkin–Lehner signs multiply to the Fricke sign*:
$`\prod_{p \mid N} \varepsilon_{p^v_p(N)}(f) = \varepsilon_N(f)`. -/
theorem prod_atkinLehnerSign_primePow_eq_frickeSign (f : Newform N k) (hχ : f.χ = 1) :
    ∏ p ∈ N.primeFactors, f.atkinLehnerSign hχ (TauCeti.Nat.isExactDivisor_primePow (p := p)) =
      f.frickeSign hχ := by
  rw [← f.atkinLehnerSign_prodPrimePow hχ N.primeFactors,
    f.atkinLehnerSign_congr hχ _ (TauCeti.Nat.isExactDivisor_self (NeZero.ne N))
      (TauCeti.Nat.isExactDivisor_self (NeZero.ne N)).prodPrimePow_primeFactors,
    f.atkinLehnerSign_self]

end Newform

end HeckeRing.GL2
