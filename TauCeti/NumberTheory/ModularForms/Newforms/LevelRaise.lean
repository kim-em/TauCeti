/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.RingEigenvalue
import TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import scripts.DocRoles

set_option doc.verso true

/-!
# Level-raising bundled good Hecke eigenforms

For a good Hecke eigenform $`f \in \operatorname{EigenformAwayFromLevel}(M, k)` and a multiple $`N`
of $`M`, every level-raise $`V_d f` with $`d \cdot M \mid N` lies in the character space of
$`\chi_f \circ \operatorname{unitsMap}(M \mid N)` and is an eigenvector of $`T_p` with eigenvalue
$`\operatorname{eigenvalue}_f(p)` at every prime $`p \nmid N`. By linearity, any nonzero cusp form
$`F` in the span of $`\{V_d f \mid d \cdot M \mid N\}` shares that nebentypus and those good-prime
eigenvalues, so
{name (full := HeckeRing.GL2.EigenformAwayFromLevel.ofForallPrime)}`EigenformAwayFromLevel.ofForallPrime`
bundles $`F` into a good Hecke eigenform at level $`N` whose eigenvalues at all indices coprime to
$`N` agree with those of $`f`.

Specialising to a single generator $`V_d f` (nonzero by injectivity of
{name (full := TauCeti.CuspForm.levelRaiseₗ)}`CuspForm.levelRaiseₗ`) gives the bundled level-raising
operator
{forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise)}`EigenformAwayFromLevel.levelRaise`,
together with its identity ($`V_1 f = f`) and composition ($`V_d(V_e f) = V_{e \cdot d} f`) laws.

## Main definitions (in {name}`HeckeRing.GL2.EigenformAwayFromLevel`)

* {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.ofMemSpanLevelRaise)}`ofMemSpanLevelRaise`:
  bundle any nonzero cusp form in $`\operatorname{span}\{V_d f \mid d \cdot M \mid N\}` as a good
  Hecke eigenform at level $`N`.
* {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise)}`levelRaise`: raise a bundled
  good Hecke eigenform along $`d \cdot M \mid N`.

## Main results (in {name}`HeckeRing.GL2.EigenformAwayFromLevel`)

* {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.ofMemSpanLevelRaise_toCuspForm)}`ofMemSpanLevelRaise_toCuspForm`,
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.ofMemSpanLevelRaise_χ)}`ofMemSpanLevelRaise_χ`,
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.ofMemSpanLevelRaise_eigenvalue)}`ofMemSpanLevelRaise_eigenvalue`:
  underlying cusp form, induced nebentypus, and eigenvalues of
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.ofMemSpanLevelRaise)}`ofMemSpanLevelRaise`.
* {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_toCuspForm)}`levelRaise_toCuspForm`,
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_χ)}`levelRaise_χ`,
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_eigenvalue)}`levelRaise_eigenvalue`,
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_one_self)}`levelRaise_one_self`,
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_levelRaise)}`levelRaise_levelRaise`:
  characteristic API and functoriality of
  {forward (full := HeckeRing.GL2.EigenformAwayFromLevel.levelRaise)}`levelRaise`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.8.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.6.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod TauCeti

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2.EigenformAwayFromLevel

variable {M N L : ℕ} {k : ℤ}

/-- Every cusp form in the level-raise span of {lean}`f` has nebentypus induced by {lean}`f.χ` and
is an eigenvector of $`T_p` for every prime $`p \nmid N` with eigenvalue
{name (full := HeckeRing.GL2.EigenformAwayFromLevel.eigenvalue)}`eigenvalue` of $`f` at $`p`. -/
private theorem mem_charSpace_and_heckeTCuspNat_of_mem_span_levelRaise [NeZero M] [NeZero N]
    (f : EigenformAwayFromLevel M k) (hMN : M ∣ N)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ N),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G}) :
    F ∈ cuspFormCharSpace k (f.χ.comp (unitsMap hMN)) ∧
      ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
        heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F =
          f.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hMN) • F := by
  refine ⟨Submodule.span_le.mpr ?_ hF, fun p hp hpN ↦ ?_⟩
  · rintro _ ⟨d, _, hd, rfl⟩
    exact CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hd f.χ f.mem_charSpace
  · have : NeZero p := ⟨hp.ne_zero⟩
    refine Module.End.mem_eigenspace_iff.mp (Submodule.span_le.mpr ?_ hF)
    rintro _ ⟨d, _, hd, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr
      (f.heckeTCuspNat_levelRaise_eq_eigenvalue_smul hd hp hpN)

/-- *Bundle any nonzero cusp form in the level-raise span of {lean}`f` as a good Hecke eigenform.*
For $`M \mid N` and any nonzero {lean}`F` in $`\operatorname{span}\{V_d f \mid d \cdot M \mid N\}`,
{lean}`F` inherits the induced nebentypus and the good eigenvalues of {lean}`f`. -/
noncomputable def ofMemSpanLevelRaise [NeZero M] [NeZero N] (f : EigenformAwayFromLevel M k)
    (hMN : M ∣ N) {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ N),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G})
    (hF0 : F ≠ 0) : EigenformAwayFromLevel N k :=
  let hprop := mem_charSpace_and_heckeTCuspNat_of_mem_span_levelRaise f hMN hF
  ofForallPrime hprop.1 hF0 fun p hp hpN ↦
    have : NeZero p := ⟨hp.ne_zero⟩
    ⟨f.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hMN), by
      rw [← heckeTCompositeGamma0_prime N hp]
      exact heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_smul_of_heckeTCuspNat_eq_smul hp
        (hprop.2 p hp hpN)⟩

/-- The underlying cusp form of {lean}`f.ofMemSpanLevelRaise hMN hF hF0` is {lean}`F`. -/
@[simp]
theorem ofMemSpanLevelRaise_toCuspForm [NeZero M] [NeZero N] (f : EigenformAwayFromLevel M k)
    (hMN : M ∣ N) {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ N),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G})
    (hF0 : F ≠ 0) :
    (f.ofMemSpanLevelRaise hMN hF hF0).toCuspForm = F := by
  rw [ofMemSpanLevelRaise, ofForallPrime_toCuspForm]

/-- The nebentypus of {lean}`f.ofMemSpanLevelRaise hMN hF hF0` is {lean}`f.χ` pulled back to
{lean}`(ZMod N)ˣ`. -/
@[simp]
theorem ofMemSpanLevelRaise_χ [NeZero M] [NeZero N] (f : EigenformAwayFromLevel M k)
    (hMN : M ∣ N) {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ N),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G})
    (hF0 : F ≠ 0) :
    (f.ofMemSpanLevelRaise hMN hF hF0).χ = f.χ.comp (unitsMap hMN) := by
  rw [ofMemSpanLevelRaise, ofForallPrime_χ]

-- Not `@[simp]`: the proof `hm` appears only on the right-hand side.
/-- The eigenvalues of {name}`ofMemSpanLevelRaise` at all good indices agree with those of
{lean}`f`. -/
theorem ofMemSpanLevelRaise_eigenvalue [NeZero M] [NeZero N] (f : EigenformAwayFromLevel M k)
    (hMN : M ∣ N) {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ N),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G})
    (hF0 : F ≠ 0) (n : ℕ+) (hn : Nat.Coprime (n : ℕ) N) (hm : Nat.Coprime (n : ℕ) M) :
    (f.ofMemSpanLevelRaise hMN hF hF0).eigenvalue n hn = f.eigenvalue n hm := by
  symm
  refine eigenvalue_eq_of_comp_unitsMap_eq_of_forall_prime f (f.ofMemSpanLevelRaise hMN hF hF0)
    hMN (f.ofMemSpanLevelRaise_χ hMN hF hF0).symm (fun p hp hpN ↦ ?_) n hm hn
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 := (f.ofMemSpanLevelRaise hMN hF hF0).heckeTCuspNat_eq_eigenvalue_smul hp hpN
  have h2 := (mem_charSpace_and_heckeTCuspNat_of_mem_span_levelRaise f hMN hF).2 p hp hpN
  rw [f.ofMemSpanLevelRaise_toCuspForm] at h1
  exact smul_left_injective ℂ hF0 (h2.symm.trans h1)

/-- *Raise the level of a bundled good Hecke eigenform* along $`d \cdot M \mid N`: the degeneracy
image $`V_d f` as an {lean}`EigenformAwayFromLevel N k`. -/
noncomputable def levelRaise [NeZero M] [NeZero N] (d : ℕ) [NeZero d] (h : d * M ∣ N)
    (f : EigenformAwayFromLevel M k) : EigenformAwayFromLevel N k :=
  f.ofMemSpanLevelRaise (dvd_of_mul_left_dvd h)
    (Submodule.subset_span ⟨d, inferInstance, h, rfl⟩)
    (by
      rw [← CuspForm.levelRaiseₗ_apply]
      exact (map_ne_zero_iff _ (CuspForm.levelRaiseₗ_injective _)).mpr f.ne_zero)

/-- The underlying cusp form of {lean}`f.levelRaise d h` is
{lean}`CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm`.
-/
@[simp]
theorem levelRaise_toCuspForm [NeZero M] [NeZero N] (d : ℕ) [NeZero d] (h : d * M ∣ N)
    (f : EigenformAwayFromLevel M k) :
    (f.levelRaise d h).toCuspForm =
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm := by
  rw [levelRaise, ofMemSpanLevelRaise_toCuspForm]

/-- The nebentypus of {lean}`f.levelRaise d h` is {lean}`f.χ` pulled back to {lean}`(ZMod N)ˣ`. -/
@[simp]
theorem levelRaise_χ [NeZero M] [NeZero N] (d : ℕ) [NeZero d] (h : d * M ∣ N)
    (f : EigenformAwayFromLevel M k) :
    (f.levelRaise d h).χ = f.χ.comp (unitsMap (dvd_of_mul_left_dvd h)) := by
  rw [levelRaise, ofMemSpanLevelRaise_χ]

-- Not `@[simp]`: the proof `hm` appears only on the right-hand side.
/-- Raising the level preserves the eigenvalue at every index coprime to the raised level. -/
theorem levelRaise_eigenvalue [NeZero M] [NeZero N] (d : ℕ) [NeZero d] (h : d * M ∣ N)
    (f : EigenformAwayFromLevel M k) (n : ℕ+)
    (hn : Nat.Coprime (n : ℕ) N) (hm : Nat.Coprime (n : ℕ) M) :
    (f.levelRaise d h).eigenvalue n hn = f.eigenvalue n hm :=
  f.ofMemSpanLevelRaise_eigenvalue _ _ _ n hn hm

/-- Raising a good Hecke eigenform by $`V_1` to its own level returns the eigenform unchanged. -/
@[simp]
theorem levelRaise_one_self [NeZero N] (h : 1 * N ∣ N) (f : EigenformAwayFromLevel N k) :
    f.levelRaise 1 h = f := by
  ext1
  rw [levelRaise_toCuspForm]
  exact _root_.CuspForm.levelRaise_one_self _ f.toCuspForm

/-- Iterated level-raising of bundled good Hecke eigenforms composes by multiplying the dilation
factors. -/
@[simp]
theorem levelRaise_levelRaise [NeZero M] [NeZero N] [NeZero L] {d e : ℕ} [NeZero d] [NeZero e]
    (he : e * M ∣ N) (hd : d * N ∣ L) (f : EigenformAwayFromLevel M k) :
    (f.levelRaise e he).levelRaise d hd =
      f.levelRaise (e * d)
        (by rw [mul_comm e d, mul_assoc]; exact (mul_dvd_mul_left d he).trans hd) := by
  ext1
  rw [levelRaise_toCuspForm, levelRaise_toCuspForm, levelRaise_toCuspForm,
    CuspForm.levelRaise_levelRaise]

end HeckeRing.GL2.EigenformAwayFromLevel

end
