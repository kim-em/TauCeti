/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.LinearAlgebra.Projectivization.PSL.Stabilizer
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
-- Non-public: `TauCeti.GL2Borel.stabilizer_mk_infty` identifies the stabilizer of `∞` with the
-- Borel subgroup.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
-- Non-public: `IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq` shows that the
-- diagonal entries of a conjugate lie in `A`.
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
-- Non-public: `Submodule.smul_span_singleton` moves the line of `∞` by `σ`.
import TauCeti.LinearAlgebra.Span.Basic
-- Non-public: fractional ideals as additive subgroups.
import TauCeti.RingTheory.FractionalIdeal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp stabilizers of the component groups $`\Gamma_0(\mathfrak{n}, \mathfrak{a})`

Let $`A` be a domain with fraction field $`K`, $`\mathfrak{n}` an ideal of $`A` and $`\mathfrak{a}`
a fractional ideal. The cusps of a subgroup $`\Gamma \le \operatorname{GL}_2(K)` are its orbits on
$`\mathbb{P}^1(K)`, and the stabilizer $`\Gamma_c` of a cusp $`c` contains the translations of
$`\Gamma` at $`c`: the elements of $`\Gamma` in the translation subgroup at $`c`, the image in
$`\operatorname{GL}_2(K)` of Mathlib's unipotent radical {name}`Matrix.SpecialLinearGroup.lineStab`
of the line $`c`, which is the conjugate $`\sigma N(K) \sigma^{-1}` of the upper unipotent group
$`N(K)` by any $`\sigma` with $`\sigma \infty = c`.

At $`\infty = [1 : 0]` everything is explicit for the component group
$`\Gamma_0(\mathfrak{n}, \mathfrak{a})` ({name}`TauCeti.Gamma0Component`): its stabilizer consists
of the matrices {forward_lean}`!![a, b; 0, d]` with $`a, d \in A^x` and $`b \in \mathfrak{a}^{-1}`,
its translations are the {forward_lean}`!![1, b; 0, 1]` with $`b \in \mathfrak{a}^{-1}`, so the
translation lattice at $`\infty` is $`\mathfrak{a}^{-1}`, and the diagonal identifies the quotient
of the stabilizer by the translations with $`A^x \times A^x`, so that the translations have index
$`(\# A^x)^2`.

At an arbitrary cusp $`c = \sigma \infty` the diagonal of $`\sigma^{-1} \gamma \sigma` still embeds
$`\Gamma_c` modulo its translations into $`K^x \times K^x`. For $`\gamma` in
$`\Gamma_0(\mathfrak{n}, \mathfrak{a})` the two diagonal entries have sum $`tr \gamma \in A` and
product $`\det \gamma \in A^x`, so they are integral over $`A`; when $`A` is integrally closed they
are units of $`A`. Hence for every subgroup $`\Gamma` of a component group the index of the
translations in $`\Gamma_c` divides $`(\# A^x)^2`, and it is finite when $`A^x` is. For the ring of
integers of an imaginary quadratic field the unit group is finite, so for the Bianchi groups and
their subgroups the translations have finite index in every cusp stabilizer; this is what lets one
test cuspidality of cohomology classes on the translation subgroups alone.

## Main results

* {forward}`TauCeti.Gamma0Component.upperRightHom_mem_iff`: the translation
  {forward_lean}`!![1, b; 0, 1]` lies in $`\Gamma_0(\mathfrak{n}, \mathfrak{a})` iff
  $`b \in \mathfrak{a}^{-1}`.
* {forward}`TauCeti.Gamma0Component.mem_stabilizer_infty_iff`: the stabilizer of $`\infty` in
  $`\Gamma_0(\mathfrak{n}, \mathfrak{a})` is
  $`\left\{\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} : a, d \in A^x, b \in \mathfrak{a}^{-1}\right\}`.
* {forward}`TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_infty`: the translations have index
  $`(\# A^x)^2` in the stabilizer of $`\infty`.
* {forward}`TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_dvd`: for $`A` integrally closed and
  $`\Gamma` a subgroup of $`\Gamma_0(\mathfrak{n}, \mathfrak{a})`, the index of the translations in
  the stabilizer of any cusp divides $`(\# A^x)^2`.
* {forward}`TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_ne_zero`: that index is finite when
  $`A^x` is finite.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, _Groups acting on hyperbolic space_, Springer, 1998,
  Chapter 7, §2.
* J. Bygott, _Modular forms and modular symbols over imaginary quadratic fields_, PhD thesis,
  University of Exeter, 1998.
-/

public section

open Matrix MulAction FractionalIdeal Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors Pointwise
open Matrix.SpecialLinearGroup (lineStab toGL)

namespace TauCeti.Gamma0Component

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {𝔫 : Ideal A} {𝔞 : FractionalIdeal A⁰ K}

/-! ### The cusp $`\infty` -/

/-- *The translation lattice at $`\infty` is $`\mathfrak{a}^{-1}`*: the translation
{lean}`!![1, b; 0, 1]` lies in $`\Gamma_0(\mathfrak{n}, \mathfrak{a})` iff
$`b \in \mathfrak{a}^{-1}`. -/
theorem upperRightHom_mem_iff {b : K} :
    GeneralLinearGroup.upperRightHom b ∈ Gamma0Component 𝔫 𝔞 ↔ b ∈ 𝔞⁻¹ := by
  refine ⟨fun h ↦ by simpa using (mem_iff.mp h).2.2.1,
    fun h ↦ mem_iff.mpr ⟨?_, ?_, by simpa using h, ?_, 1, ?_⟩⟩ <;>
    simp [det_fin_two]

omit [IsDomain A] in
/-- If the images of $`a, d \in A` multiply to the image of a unit of {lean}`A`, then {lean}`a` and
{lean}`d` are units. -/
private theorem isUnit_of_algebraMap_mul_eq {a d : A} {u : Aˣ}
    (h : algebraMap A K a * algebraMap A K d = algebraMap A K u) : IsUnit a ∧ IsUnit d := by
  have had : IsUnit (a * d) := by
    convert u.isUnit
    exact IsFractionRing.injective A K (by rw [map_mul, h])
  exact ⟨isUnit_of_mul_isUnit_left had, isUnit_of_mul_isUnit_right had⟩

/-- The upper-triangular elements of $`\Gamma_0(\mathfrak{n}, \mathfrak{a})` are the
{forward_lean}`!![a, b; 0, d]` with $`a, d \in A^x` and $`b \in \mathfrak{a}^{-1}`. -/
private theorem mem_inf_GL2Borel_iff {γ : GL (Fin 2) K} :
    γ ∈ Gamma0Component 𝔫 𝔞 ⊓ GL2Borel K ↔ ∃ a d : Aˣ, ∃ b ∈ 𝔞⁻¹,
      GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
        (Units.map (algebraMap A K).toMonoidHom d) b = γ := by
  constructor
  · rintro ⟨hγ, hB⟩
    obtain ⟨h00, h11, h01, -, u, hu⟩ := mem_iff.mp hγ
    have h10 := GL2Borel.mem_iff.mp hB
    obtain ⟨a, ha⟩ := (mem_one_iff A⁰).mp h00
    obtain ⟨d, hd⟩ := (mem_one_iff A⁰).mp h11
    -- The diagonal entries multiply to the unit determinant, so both are units.
    obtain ⟨ha', hd'⟩ := isUnit_of_algebraMap_mul_eq (a := a) (d := d) (u := u)
      (by rw [ha, hd, hu, det_fin_two, h10, mul_zero, sub_zero])
    refine ⟨ha'.unit, hd'.unit, _, h01, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hd, h10]
  · rintro ⟨a, d, b, hb, rfl⟩
    refine ⟨mem_iff.mpr ⟨?_, ?_, by simpa using hb, ?_, a * d, ?_⟩, GL2Borel.mk_mem _ _ _⟩ <;>
      simp [det_fin_two]

/-- *The stabilizer of $`\infty` in $`\Gamma_0(\mathfrak{n}, \mathfrak{a})`* consists of the
matrices {forward_lean}`!![a, b; 0, d]` with $`a, d \in A^x` and $`b \in \mathfrak{a}^{-1}`. -/
theorem mem_stabilizer_infty_iff {γ : Gamma0Component 𝔫 𝔞} :
    γ ∈ stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp)) ↔ ∃ a d : Aˣ, ∃ b ∈ 𝔞⁻¹,
      GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
        (Units.map (algebraMap A K).toMonoidHom d) b = γ := by
  rw [← stabilizer_subgroupOf, Subgroup.mem_subgroupOf, GL2Borel.stabilizer_mk_infty,
    ← mem_inf_GL2Borel_iff]
  exact ⟨fun h ↦ ⟨γ.property, h⟩, fun h ↦ h.2⟩

/-! ### The diagonal of a cusp stabilizer -/

/-- For {lean}`σ` carrying $`\infty` to {lean}`c`, the diagonal of the upper-triangular matrix
$`\sigma^{-1} \gamma \sigma`, for $`\gamma` in the stabilizer of {lean}`c` in {lean}`Γ`. Its kernel
is the group of translations of {lean}`Γ` at {lean}`c`. -/
private noncomputable def diagConj (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) : stabilizer Γ c →* Kˣ × Kˣ :=
  GL2Borel.diag.comp <|
    ((MulAut.conj σ⁻¹).toMonoidHom.comp (Γ.subtype.comp (stabilizer Γ c).subtype)).codRestrict
      (GL2Borel K) fun γ ↦ by
        have hγ : ((γ : Γ) : GL (Fin 2) K) • c = c := mem_stabilizer_iff.mp γ.property
        rw [← GL2Borel.stabilizer_mk_infty, mem_stabilizer_iff]
        simp [mul_smul, hσ, hγ, inv_smul_eq_iff]

private theorem diagConj_fst (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((diagConj Γ c σ hσ γ).1 : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 0 0 := by
  simp [diagConj]

private theorem diagConj_snd (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((diagConj Γ c σ hσ γ).2 : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 1 1 := by
  simp [diagConj]

/-- The product of the two diagonal entries is the determinant. -/
private theorem diagConj_fst_mul_snd (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    (diagConj Γ c σ hσ γ).1 * (diagConj Γ c σ hσ γ).2 =
      GeneralLinearGroup.det ((γ : Γ) : GL (Fin 2) K) := by
  rw [diagConj, MonoidHom.comp_apply, ← GL2Borel.det_diag]
  simp [mul_comm]

/-- The sum of the two diagonal entries is the trace. -/
private theorem diagConj_fst_add_snd (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((diagConj Γ c σ hσ γ).1 : K) + (diagConj Γ c σ hσ γ).2 =
      trace (((γ : Γ) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  rw [diagConj_fst, diagConj_snd, ← trace_fin_two, Units.val_mul, Units.val_mul,
    trace_units_conj']

/-- The kernel of {name}`diagConj` is the group of translations of {lean}`Γ` at {lean}`c`. -/
private theorem ker_diagConj (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))
    (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    (diagConj Γ c σ hσ).ker =
      (((lineStab c.submodule).map toGL).subgroupOf Γ).subgroupOf (stabilizer Γ c) := by
  subst hσ
  ext γ
  have hc : (σ • mk K ![(1 : K), 0] (by simp)).submodule = σ • (K ∙ ![(1 : K), 0]) := by
    rw [smul_mk, submodule_mk]
    exact (Submodule.smul_span_singleton σ _).symm
  rw [MonoidHom.mem_ker, diagConj, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    GL2Borel.mem_ker_diag_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, hc,
    SpecialLinearGroup.map_toGL_lineStab_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    SpecialLinearGroup.mem_map_toGL_lineStab_infty_iff]
  -- What is left is the definition of `diagConj` and of the inverse conjugation by `σ`. `smul_mk`
  -- is excluded so that `simp` leaves alone the cusp in the type of `γ`.
  exact exists_congr fun b ↦ by
    rw [Subtype.ext_iff, GL2Borel.coe_unipotentHom, eq_comm, MonoidHom.codRestrict_apply]
    simp [MulAut.smul_def, -smul_mk]

/-- The index of the translations in a cusp stabilizer is the order of the image of
{name}`diagConj`. -/
private theorem relIndex_eq_natCard_range_diagConj (Γ : Subgroup (GL (Fin 2) K))
    (c : ℙ K (Fin 2 → K)) (σ : GL (Fin 2) K) (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) =
      Nat.card (diagConj Γ c σ hσ).range := by
  rw [Subgroup.relIndex, ← ker_diagConj, Subgroup.index_ker]

omit [IsDomain A] in
/-- The pairs of units of {lean}`A`, as a subgroup of $`K^x \times K^x`, have $`(\# A^x)^2`
elements. -/
private theorem natCard_range_prodMap_unitsMap :
    Nat.card ((Units.map (algebraMap A K).toMonoidHom).prodMap
      (Units.map (algebraMap A K).toMonoidHom)).range = Nat.card Aˣ ^ 2 := by
  have hinj := Units.map_injective (f := (algebraMap A K).toMonoidHom)
    (IsFractionRing.injective A K)
  rw [Nat.card_congr (MonoidHom.ofInjective (f := (Units.map (algebraMap A K).toMonoidHom).prodMap
    (Units.map (algebraMap A K).toMonoidHom)) (by
      rw [MonoidHom.coe_prodMap]; exact hinj.prodMap hinj)).toEquiv.symm, Nat.card_prod, sq]

/-- For a subgroup of $`\Gamma_0(\mathfrak{n}, \mathfrak{a})` and {lean}`A` integrally closed, the
diagonal entries of $`\sigma^{-1} \gamma \sigma` are units of {lean}`A`: they have sum
$`tr \gamma \in A` and product $`\det \gamma \in A^x`. -/
private theorem range_diagConj_le [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) (σ : GL (Fin 2) K)
    (hσ : σ • mk K ![(1 : K), 0] (by simp) = c) :
    (diagConj Γ c σ hσ).range ≤ ((Units.map (algebraMap A K).toMonoidHom).prodMap
      (Units.map (algebraMap A K).toMonoidHom)).range := by
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹IsIntegrallyClosed A›
  rintro _ ⟨γ, rfl⟩
  obtain ⟨h00, h11, -, -, u, hu⟩ := mem_iff.mp (hΓ (γ : Γ).property)
  obtain ⟨t, ht⟩ := (mem_one_iff A⁰).mp (add_mem h00 h11)
  set x : K := ((diagConj Γ c σ hσ γ).1 : K)
  set y : K := ((diagConj Γ c σ hσ γ).2 : K)
  have hs : x + y = algebraMap A K t := by rw [diagConj_fst_add_snd, trace_fin_two, ht]
  have hp : x * y = algebraMap A K u := by
    rw [← Units.val_mul, diagConj_fst_mul_snd, GeneralLinearGroup.val_det_apply, hu]
  -- The diagonal entries are roots of `X ^ 2 - t X + u`, so they lie in `A`, and are units there.
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq hs hp
  obtain ⟨d, hd⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_add_eq_of_mul_eq
    ((add_comm y x).trans hs) ((mul_comm y x).trans hp)
  obtain ⟨ha', hd'⟩ := isUnit_of_algebraMap_mul_eq (a := a) (d := d) (u := u)
    (by rw [ha, hd, hp])
  exact ⟨(ha'.unit, hd'.unit),
    Prod.ext (Units.ext (by simpa using ha)) (Units.ext (by simpa using hd))⟩

/-! ### The index of the translations -/

/-- *The translations have index $`(\# A^x)^2` in the stabilizer of $`\infty`* in
$`\Gamma_0(\mathfrak{n}, \mathfrak{a})`: the diagonal
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \mapsto (a, d)` identifies the stabilizer modulo the
translations with $`A^x \times A^x`. Both sides are $`0` when $`A^x` is infinite. -/
theorem relIndex_map_toGL_lineStab_infty :
    (((lineStab (mk K ![(1 : K), 0] (by simp)).submodule).map toGL).subgroupOf
        (Gamma0Component 𝔫 𝔞)).relIndex
      (stabilizer (Gamma0Component 𝔫 𝔞) (mk K ![(1 : K), 0] (by simp))) = Nat.card Aˣ ^ 2 := by
  have h : (diagConj (Gamma0Component 𝔫 𝔞) _ 1 (one_smul _ _)).range =
      ((Units.map (algebraMap A K).toMonoidHom).prodMap
        (Units.map (algebraMap A K).toMonoidHom)).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨γ, rfl⟩
      obtain ⟨a, d, b, -, hγ⟩ := mem_stabilizer_infty_iff.mp γ.property
      refine ⟨(a, d), Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
      · simp [diagConj_fst, ← hγ]
      · simp [diagConj_snd, ← hγ]
    · rintro _ ⟨⟨a, d⟩, rfl⟩
      have hmem : GL2Borel.mk (Units.map (algebraMap A K).toMonoidHom a)
          (Units.map (algebraMap A K).toMonoidHom d) 0 ∈ Gamma0Component 𝔫 𝔞 :=
        (mem_inf_GL2Borel_iff.mpr ⟨a, d, 0, FractionalIdeal.zero_mem _, rfl⟩).1
      refine ⟨⟨⟨_, hmem⟩, mem_stabilizer_infty_iff.mpr
        ⟨a, d, 0, FractionalIdeal.zero_mem _, rfl⟩⟩, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
      · simp [diagConj_fst]
      · simp [diagConj_snd]
  rw [relIndex_eq_natCard_range_diagConj _ _ 1 (one_smul _ _), h,
    natCard_range_prodMap_unitsMap]

/-- *The translations have index dividing $`(\# A^x)^2` in every cusp stabilizer* of a subgroup
{lean}`Γ` of $`\Gamma_0(\mathfrak{n}, \mathfrak{a})`, for {lean}`A` integrally closed: for $`\sigma`
with $`\sigma \infty = c`, the diagonal of $`\sigma^{-1} \gamma \sigma` embeds the stabilizer of
{lean}`c` modulo the translations into $`A^x \times A^x`. -/
theorem relIndex_map_toGL_lineStab_dvd [IsIntegrallyClosed A] {Γ : Subgroup (GL (Fin 2) K)}
    (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ∣
      Nat.card Aˣ ^ 2 := by
  obtain ⟨τ, hτ⟩ := exists_smul_eq (SpecialLinearGroup (Fin 2) K) (mk K ![(1 : K), 0] (by simp)) c
  rw [relIndex_eq_natCard_range_diagConj Γ c (toGL τ) hτ, ← natCard_range_prodMap_unitsMap (K := K)]
  exact Subgroup.card_dvd_of_le (range_diagConj_le hΓ c (toGL τ) hτ)

/-- *The translations have finite index in every cusp stabilizer* of a subgroup of
$`\Gamma_0(\mathfrak{n}, \mathfrak{a})`, for {lean}`A` integrally closed with finitely many units,
such as the ring of integers of an imaginary quadratic field. -/
theorem relIndex_map_toGL_lineStab_ne_zero [IsIntegrallyClosed A] [Finite Aˣ]
    {Γ : Subgroup (GL (Fin 2) K)} (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) (c : ℙ K (Fin 2 → K)) :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ≠ 0 :=
  ne_zero_of_dvd_ne_zero (pow_ne_zero 2 (Nat.card_pos (α := Aˣ)).ne')
    (relIndex_map_toGL_lineStab_dvd hΓ c)

end TauCeti.Gamma0Component
