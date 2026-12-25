/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.PrimeDecomposition
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-primary Hecke ring of $`\operatorname{GL}_n`

The $`p`-primary matrices are the elements of $`\operatorname{GL}_n(\mathbb{Q})` with integer
entries whose determinant is a power of $`p`. They form a submonoid $`\Delta_p` of Shimura's
$`\Delta`, and enlarging $`\Delta_p` to $`\Delta` embeds the Hecke ring
$`\mathbb{T}(\Delta_p, \operatorname{SL}_n(\mathbb{Z}))` into the integral Hecke ring of
$`\operatorname{GL}_n`. For a prime $`p`, the elementary divisors of a $`p`-primary matrix are
powers of $`p`, so its double coset is $`T(p^{e_1}, \ldots, p^{e_n})` for a monotone $`e`, and the
image of the embedding is Shimura's $`p`-local subring $`R_p` ({name}`HeckeRing.GLn.pLocalSubring`).
This presents $`R_p` as the Hecke ring of a Hecke triple in its own right, which is the form in
which it is compared with the local Hecke ring of $`\operatorname{GL}_n(\mathbb{Q}_p)`.

## Main definitions

* {forward_lean}`HeckeRing.GLn.pPrimaryInt n p`: the submonoid $`\Delta_p` of $`p`-primary matrices.
* {forward_lean}`HeckeRing.GLn.PPrimaryHeckeRing n p`: the Hecke ring
  $`\mathbb{T}(\Delta_p, \operatorname{SL}_n(\mathbb{Z}))` over $`\mathbb{Z}`.
* {forward_lean}`HeckeRing.GLn.pPrimaryToIntegral n p`: its embedding into
  {forward_lean (ns := HeckeRing.GLn)}`IntegralHeckeRing n`.
* {forward}`HeckeRing.GLn.pPrimaryEquivPLocalSubring` applied to $`n` and $`p`: the ring isomorphism
  onto {forward_lean (ns := HeckeRing.GLn)}`pLocalSubring n p`.

## Main results

* {forward}`HeckeRing.GLn.exists_monotone_mk_eq_diagCoset`: the double coset of a $`p`-primary
  matrix is {forward_lean (ns := HeckeRing.GLn)}`diagCoset (primePowDiag n p e)` for a monotone
  $`e`.
* {forward}`HeckeRing.GLn.range_pPrimaryToIntegral`: the image of
  {forward_lean (ns := HeckeRing.GLn)}`pPrimaryToIntegral n p` is $`R_p`.
* {forward}`HeckeRing.GLn.deg_pPrimaryToIntegral`:
  {forward_lean (ns := HeckeRing.GLn)}`pPrimaryToIntegral n p` preserves degrees, a case of
  {name}`HeckeCosetModule.deg_mapSubmonoidRingHom`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.2.
-/

public section

open Matrix DoubleCoset
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable (n p : ℕ)

section Submonoid

/-- The {lean}`p`-primary matrices: the elements of $`\operatorname{GL}_n(\mathbb{Q})` with integer
entries whose determinant is a power of {lean}`p`. -/
noncomputable def pPrimaryInt : Submonoid (GL (Fin n) ℚ) where
  carrier := {g | HasIntEntries n g ∧ ∃ k : ℕ, (g : Matrix (Fin n) (Fin n) ℚ).det = (p : ℚ) ^ k}
  one_mem' := ⟨hasIntEntries_one n, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, k, hk⟩ ⟨hb, l, hl⟩
    exact ⟨HasIntEntries.mul n ha hb, k + l, by rw [Units.val_mul, det_mul, hk, hl, pow_add]⟩

variable {n p} in
/-- Membership in {name}`pPrimaryInt`: integer entries and a power of {lean}`p` as determinant. -/
@[simp]
theorem mem_pPrimaryInt_iff {g : GL (Fin n) ℚ} :
    g ∈ pPrimaryInt n p ↔
      HasIntEntries n g ∧ ∃ k : ℕ, (g : Matrix (Fin n) (Fin n) ℚ).det = (p : ℚ) ^ k :=
  Iff.rfl

/-- {lean}`p`-primary matrices have positive determinant, so they lie in Shimura's $`\Delta`. -/
theorem pPrimaryInt_le_posDetInt : pPrimaryInt n p ≤ posDetInt n := by
  rintro g ⟨hg, k, hk⟩
  have hne := (Matrix.isUnits_det_units g).ne_zero
  rw [hk] at hne
  exact (mem_posDetInt_iff n).mpr ⟨hg, hk ▸ lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩

/-- $`\operatorname{SL}_n(\mathbb{Z})` consists of {lean}`p`-primary matrices, of determinant
$`p^0`. -/
theorem SLnZ_le_pPrimaryInt : (SLnZ n).toSubmonoid ≤ pPrimaryInt n p :=
  fun _ hg ↦ ⟨hasIntEntries_of_mem_SLnZ n hg, 0, by rw [det_eq_one_of_mem_SLnZ n hg, pow_zero]⟩

/-- {lean}`natDiagGL n (primePowDiag n p e)` is {lean}`p`-primary. It is the diagonal matrix
$`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` when every $`p^{e_i}` is positive, and the
identity, by the convention of {name}`natDiagGL`, when some $`p^{e_i}` vanishes, which happens only
for $`p = 0`. -/
theorem natDiagGL_primePowDiag_mem_pPrimaryInt (e : Fin n → ℕ) :
    natDiagGL n (primePowDiag n p e) ∈ pPrimaryInt n p := by
  by_cases he : ∀ i, 0 < primePowDiag n p e i
  · refine ⟨hasIntEntries_natDiagGL n _, ∑ i, e i, ?_⟩
    rw [natDiagGL_det n _ he, ← Finset.prod_pow_eq_pow_sum]
    simp
  · rw [natDiagGL_of_not_pos n he]
    exact (pPrimaryInt n p).one_mem

/-- The {lean}`p`-primary Hecke triple
$`(\operatorname{SL}_n(\mathbb{Z}), \Delta_p, \operatorname{SL}_n(\mathbb{Z}))`. -/
instance : IsHeckeTriple (pPrimaryInt n p) (SLnZ n) (SLnZ n) :=
  IsHeckeTriple.of_diagonal (SLnZ_le_pPrimaryInt n p)
    ((pPrimaryInt_le_posDetInt n p).trans (posDetInt_le_commensurator n))

end Submonoid

section ElementaryDivisors

variable {n p}

/-- *{lean}`p`-primary double cosets are diagonal with {lean}`p`-power entries.* For a prime
{lean}`p`, the double coset of a {lean}`p`-primary matrix is $`T(p^{e_1}, \ldots, p^{e_n})` for a
monotone $`e`: its elementary divisors divide the determinant, a power of {lean}`p`, and divide one
another. -/
theorem exists_monotone_mk_eq_diagCoset [hp : Fact p.Prime] {g : posDetInt n}
    (hg : (g : GL (Fin n) ℚ) ∈ pPrimaryInt n p) :
    ∃ e : Fin n → ℕ, Monotone e ∧
      HeckeCoset.mk (SLnZ n) (SLnZ n) g = diagCoset (primePowDiag n p e) := by
  obtain ⟨a, ha, hchain, hD⟩ := exists_diagonal_representative (HeckeCoset.mk (SLnZ n) (SLnZ n) g)
  obtain ⟨-, k, hk⟩ := hg
  have hprod : ∏ i, a i = p ^ k := by
    have h := (det_eq_of_mem_doubleCoset_SLnZ n
      (mem_doubleCoset_natDiagGL_of_mk_eq_diagCoset hD)).symm.trans hk
    rw [natDiagGL_det n a ha] at h
    exact_mod_cast h
  have hpow (i : Fin n) : ∃ m, a i = p ^ m := by
    obtain ⟨m, -, hm⟩ :=
      (Nat.dvd_prime_pow hp.out).mp (hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i))
    exact ⟨m, hm⟩
  choose e he using hpow
  refine ⟨e, fun i j hij ↦ ?_, ?_⟩
  · have hdvd := isDvdChain_iff.mp hchain hij
    rw [he i, he j] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  · rw [hD]
    exact congrArg diagCoset (funext fun i ↦ (he i).trans (primePowDiag_apply n p e i).symm)

end ElementaryDivisors

section Ring

/-- The {lean}`p`-primary Hecke ring $`\mathbb{T}(\Delta_p, \operatorname{SL}_n(\mathbb{Z}))` over
$`\mathbb{Z}`. -/
abbrev PPrimaryHeckeRing := 𝕋 (pPrimaryInt n p) (SLnZ n) ℤ

/-- The embedding of the {lean}`p`-primary Hecke ring into the integral Hecke ring of
$`\operatorname{GL}_n`, by enlarging $`\Delta_p` to $`\Delta`. -/
noncomputable def pPrimaryToIntegral : PPrimaryHeckeRing n p →+* IntegralHeckeRing n :=
  HeckeCosetModule.mapSubmonoidRingHom ℤ (pPrimaryInt_le_posDetInt n p)

/-- {name}`pPrimaryToIntegral` sends a basis element to the basis element of the same double coset.
-/
@[simp]
theorem pPrimaryToIntegral_single (D : HeckeCoset (pPrimaryInt n p) (SLnZ n) (SLnZ n)) (b : ℤ) :
    pPrimaryToIntegral n p (HeckeCosetModule.single ℤ D b) =
      HeckeCosetModule.single ℤ (D.map (pPrimaryInt_le_posDetInt n p) le_rfl le_rfl) b :=
  HeckeCosetModule.mapSubmonoidRingHom_single ℤ _ D b

/-- {name}`pPrimaryToIntegral` is injective. -/
theorem pPrimaryToIntegral_injective : Function.Injective (pPrimaryToIntegral n p) :=
  HeckeCosetModule.mapSubmonoidRingHom_injective ℤ _

/-- *{name}`pPrimaryToIntegral` preserves degrees*: a double coset of {lean}`p`-primary matrices has
the same left cosets in both Hecke triples. -/
@[simp]
theorem deg_pPrimaryToIntegral (f : PPrimaryHeckeRing n p) :
    LeftCosetModule.deg (posDetInt n) (SLnZ n) ℤ (pPrimaryToIntegral n p f) =
      LeftCosetModule.deg (pPrimaryInt n p) (SLnZ n) ℤ f :=
  HeckeCosetModule.deg_mapSubmonoidRingHom ℤ (pPrimaryInt_le_posDetInt n p) f

/-- {name}`pPrimaryToIntegral` sends the basis element of {lean}`natDiagGL n (primePowDiag n p e)`
to {lean}`diagElem (primePowDiag n p e)`, that is the double coset of
$`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` to $`T(p^{e_1}, \ldots, p^{e_n})`. When some
$`p^{e_i}` vanishes, which happens only for $`p = 0`, both sides are the identity, by the convention
of {name}`natDiagGL`. -/
theorem pPrimaryToIntegral_single_natDiagGL (e : Fin n → ℕ) :
    pPrimaryToIntegral n p (HeckeCosetModule.single ℤ (HeckeCoset.mk (SLnZ n) (SLnZ n)
      ⟨natDiagGL n (primePowDiag n p e), natDiagGL_primePowDiag_mem_pPrimaryInt n p e⟩) 1) =
        diagElem (primePowDiag n p e) := by
  rw [pPrimaryToIntegral_single, HeckeCoset.map_mk, diagElem_def, diagCoset_def]
  exact congrArg (HeckeCosetModule.single ℤ · 1)
    (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- *The {lean}`p`-primary Hecke ring is Shimura's {lean}`p`-local subring.* For a prime {lean}`p`,
the image of {lean}`pPrimaryToIntegral n p` is $`R_p`: the monotone generators
$`T(p^{e_1}, \ldots, p^{e_n})` of $`R_p` are images of basis elements, and conversely every
{lean}`p`-primary double coset is one of them ({name}`exists_monotone_mk_eq_diagCoset`). -/
theorem range_pPrimaryToIntegral [Fact p.Prime] :
    (pPrimaryToIntegral n p).range = pLocalSubring n p := by
  refine le_antisymm ?_ ((pLocalSubring_le_iff n p _).mpr fun e _ ↦
    ⟨_, pPrimaryToIntegral_single_natDiagGL n p e⟩)
  rintro _ ⟨f, rfl⟩
  induction f using HeckeCosetModule.induction_linear with
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd f g hf hg => rw [map_add]; exact add_mem hf hg
  | hsingle D b =>
    induction D using HeckeCoset.induction with
    | h g =>
      obtain ⟨e, -, hD⟩ :=
        exists_monotone_mk_eq_diagCoset (g := ⟨g, pPrimaryInt_le_posDetInt n p g.property⟩)
          g.property
      rw [pPrimaryToIntegral_single, HeckeCoset.map_mk, ← HeckeCosetModule.smul_single_one]
      refine zsmul_mem ?_ b
      convert diagElem_primePowDiag_mem_pLocalSubring n p e
      rw [diagElem_def, ← hD]
      exact congrArg (HeckeCosetModule.single ℤ · 1)
        (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- *The {lean}`p`-primary Hecke ring as Shimura's {lean}`p`-local subring*:
{name}`pPrimaryToIntegral` corestricted to its image $`R_p`. -/
noncomputable def pPrimaryEquivPLocalSubring [Fact p.Prime] :
    PPrimaryHeckeRing n p ≃+* pLocalSubring n p :=
  (RingEquiv.ofBijective (pPrimaryToIntegral n p).rangeRestrict
    ⟨fun _ _ h ↦ pPrimaryToIntegral_injective n p (congrArg Subtype.val h),
      (pPrimaryToIntegral n p).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (range_pPrimaryToIntegral n p))

/-- {name}`pPrimaryEquivPLocalSubring` is {name}`pPrimaryToIntegral` with values in $`R_p`. -/
@[simp]
theorem coe_pPrimaryEquivPLocalSubring [Fact p.Prime] (f : PPrimaryHeckeRing n p) :
    (pPrimaryEquivPLocalSubring n p f : IntegralHeckeRing n) = pPrimaryToIntegral n p f :=
  (rfl)

end Ring

end HeckeRing.GLn
