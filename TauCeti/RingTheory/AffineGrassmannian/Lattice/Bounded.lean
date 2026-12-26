/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.PowerSeries.TorsionQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattices of bounded pole order

Let $`R` be a commutative ring and $`\iota` a finite type. The $`R`-points of the loop Grassmannian
of $`\operatorname{GL}_{\iota}` are the finite projective lattices
$`\Lambda \subseteq R(\!(X)\!)^{\iota}` over $`R[\![X]\!]`
($`\operatorname{ProjectiveLattice}(R[\![X]\!], R(\!(X)\!), \iota \to R(\!(X)\!))`). Such a lattice
is _bounded by_ $`N` ({forward}`TauCeti.ProjectiveLattice.IsBounded`) when

$`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`,

where $`X^{a} R[\![X]\!]^{\iota}` ({forward}`TauCeti.LaurentSeries.piLattice`) is the lattice
{name}`TauCeti.diagonalLattice` of the constant cocharacter $`a`. The bounded lattices are the
points of the chart of pole order $`N` of the loop Grassmannian. This file identifies them with
linear-algebra data on the finite free $`R`-module

$`M_N = X^{-N} R[\![X]\!]^{\iota} / X^{N} R[\![X]\!]^{\iota}`
({forward}`TauCeti.LaurentSeries.boundedLatticeQuotient`),

whose coordinates are the Laurent coefficients at the exponents $`-N \le n < N`
({forward}`TauCeti.LaurentSeries.piLatticeQuotientEquiv`, built from
{name}`TauCeti.LaurentSeries.latticeQuotientEquiv`), so that it is free of rank $`2N \cdot \#\iota`.

{forward}`TauCeti.ProjectiveLattice.boundedEquiv` is a bijection between the lattices bounded by
$`N` and the $`R`-submodules $`W \subseteq M_N` that multiplication by $`X` preserves and whose
quotient $`M_N / W` is finite projective over $`R`: it sends $`\Lambda` to its image
$`\Lambda / X^{N} R[\![X]\!]^{\iota}`. The coefficient ring is arbitrary; nonreduced rings are
allowed. The content is that the finite projectivity of $`\Lambda` over $`R[\![X]\!]` corresponds
exactly to the finite projectivity of $`M_N / W \cong X^{-N} R[\![X]\!]^{\iota} / \Lambda` over
$`R`, which is {name}`TauCeti.PowerSeries.projective_of_projective_quotient` and
{name}`TauCeti.PowerSeries.flat_quotient_of_flat`.

Every lattice is bounded by some $`N` ({forward}`TauCeti.ProjectiveLattice.exists_isBounded`), and
the standard lattice is the only lattice bounded by $`0`
({forward}`TauCeti.ProjectiveLattice.isBounded_zero_iff`).

This file uses the $`R[\![X]\!]`-algebra structure of $`R(\!(X)\!)` from Mathlib, the one making
$`R(\!(X)\!)` the localization of $`R[\![X]\!]` at the powers of $`X`, and the coefficientwise
action of $`R` on $`R(\!(X)\!)`, which form a scalar tower $`R \to R[\![X]\!] \to R(\!(X)\!)` by an
instance of {module}`TauCeti.RingTheory.LaurentSeries.Basic`.

## Main declarations

* {forward}`TauCeti.LaurentSeries.piLattice` R ι a: the lattice $`X^{a} R[\![X]\!]^{\iota}`.
* {forward}`TauCeti.ProjectiveLattice.IsBounded` N Λ:
  $`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`.
* {forward}`TauCeti.LaurentSeries.boundedLatticeQuotient` R ι N: the $`R[\![X]\!]`-module $`M_N`.
* {forward}`TauCeti.LaurentSeries.piLatticeQuotientEquiv`: coefficients of coordinate jets on
  $`[a,b)`.
* {forward}`TauCeti.ProjectiveLattice.boundedEquiv`: lattices bounded by $`N` correspond to the
  $`X`-stable $`R`-submodules of $`M_N` with finite projective quotient.
* {forward}`TauCeti.LaurentSeries.fg_and_projective_iff_projective_quotient`: a submodule between
  $`X^{N} R[\![X]\!]^{\iota}` and $`X^{-N} R[\![X]\!]^{\iota}` is finite projective over
  $`R[\![X]\!]` exactly when its cokernel in $`M_N` is projective over $`R` (its finiteness is
  automatic).
* {forward}`TauCeti.ProjectiveLattice.exists_isBounded`: every lattice is bounded by some $`N`.

## References

* X. Zhu, _An introduction to affine Grassmannians and the geometric Satake equivalence_,
  §1.1.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

variable (ι : Type*)

variable (R) in
/-- The lattice $`X^{a} R[\![X]\!]^{\iota} \subseteq R(\!(X)\!)^{\iota}` of the vectors whose
coordinates have vanishing coefficients below {lean}`a`: the lattice {name}`TauCeti.diagonalLattice`
of the constant cocharacter {lean}`a`, evaluated at the unit $`X`. -/
noncomputable abbrev piLattice (a : ℤ) : Submodule R⟦X⟧ (ι → R⸨X⸩) :=
  diagonalLattice (fun _ : ι ↦ a) (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))

variable {ι}

/-- Membership in $`X^{a} R[\![X]\!]^{\iota}`, the lattice of the constant cocharacter {lean}`a`:
every coordinate has vanishing coefficients below {lean}`a`. -/
theorem mem_piLattice_iff {a : ℤ} {v : ι → R⸨X⸩} :
    v ∈ piLattice R ι a ↔
      ∀ i, v i ∈ TauCeti.LaurentSeries.lattice R R a := by
  simp only [mem_diagonalLattice, algebraMap_isUnit_X_unit_eq_unitX, val_unitX_zpow,
    mem_lattice_iff_exists, LaurentSeries.coe_algebraMap]
  exact forall_congr' fun i ↦ ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩

end TauCeti.LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The lattices $`X^{a} R[\![X]\!]^{\iota}` decrease in {lean}`a`. -/
theorem piLattice_antitone :
    Antitone fun a : ℤ ↦ piLattice R ι a :=
  fun _ _ hab _ hv ↦ mem_piLattice_iff.mpr fun i ↦
    lattice_antitone hab (mem_piLattice_iff.mp hv i)

variable (R ι) in
/-- The finite-jet module $`M_N = X^{-N} R[\![X]\!]^{\iota} / X^{N} R[\![X]\!]^{\iota}` over
{lean}`R⟦X⟧`. As an {lean}`R`-module its coordinates are the Laurent coefficients at the exponents
$`-N \le n < N` ({forward}`TauCeti.LaurentSeries.piLatticeQuotientEquiv`); for finite {lean}`ι` it
is free of rank $`2N \cdot \#\iota`. -/
abbrev boundedLatticeQuotient (N : ℕ) :=
  piLattice R ι (-N : ℤ) ⧸
    (piLattice R ι (N : ℤ)).comap
      (piLattice R ι (-N : ℤ)).subtype

/-- A coordinate of a vector of $`X^{a} R[\![X]\!]^{\iota}`, as an element of $`X^{a} R[\![X]\!]`.
-/
private noncomputable def latticeCoord (a : ℤ) (i : ι) :
    piLattice R ι a →ₗ[R] lattice R R a :=
  (LinearMap.proj i ∘ₗ
      (piLattice R ι a).subtype.restrictScalars R
    ).codRestrict (lattice R R a) fun v ↦ mem_piLattice_iff.mp v.property i

private theorem coe_latticeCoord (a : ℤ) (i : ι)
    (v : piLattice R ι a) :
    (latticeCoord a i v : R⸨X⸩) = (v : ι → R⸨X⸩) i :=
  rfl

/-- The coefficients at $`a \le n < b` of the coordinates of a vector of
$`X^{a} R[\![X]\!]^{\iota}`. -/
private noncomputable def latticeCoeff (a b : ℤ) :
    piLattice R ι a →ₗ[R]
      (ι → Finset.Ico a b → R) :=
  LinearMap.pi fun i ↦
    (latticeQuotientEquiv R R a b).toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ latticeCoord a i

private theorem latticeCoeff_apply (a b : ℤ)
    (v : piLattice R ι a) (i : ι)
    (m : Finset.Ico a b) : latticeCoeff a b v i m = ((v : ι → R⸨X⸩) i).coeff m := by
  simp [latticeCoeff, latticeQuotientEquiv_mk, coe_latticeCoord]

private theorem ker_latticeCoeff (a b : ℤ) :
    LinearMap.ker (latticeCoeff (R := R) (ι := ι) a b) =
      ((piLattice R ι b).comap
        (piLattice R ι a).subtype).restrictScalars
          R := by
  rw [latticeCoeff, LinearMap.ker_pi]
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Submodule.restrictScalars_mem,
    Submodule.mem_comap, Submodule.subtype_apply, mem_piLattice_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Submodule.Quotient.mk_eq_zero, coe_latticeCoord]

private theorem latticeCoeff_surjective (a b : ℤ) :
    Function.Surjective (latticeCoeff (R := R) (ι := ι) a b) := by
  intro g
  choose f hf using fun i : ι ↦
    (Submodule.mkQ_surjective _) ((latticeQuotientEquiv R R a b).symm (g i))
  refine ⟨⟨fun i ↦ f i, mem_piLattice_iff.mpr fun i ↦ (f i).property⟩, ?_⟩
  funext i m
  have hi := congrFun (congrArg (latticeQuotientEquiv R R a b) (hf i)) m
  simpa [latticeCoeff_apply, latticeQuotientEquiv_mk] using hi

variable (R ι) in
/-- For arbitrary coordinate types, the coefficients of a jet on $`[a,b)` are its coordinates
at those exponents, through {name}`TauCeti.LaurentSeries.latticeQuotientEquiv`. -/
noncomputable def piLatticeQuotientEquiv (a b : ℤ) :
    (piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) ≃ₗ[R]
      (ι → Finset.Ico a b → R) :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (ker_latticeCoeff a b).symm).trans <|
      (latticeCoeff a b).quotKerEquivOfSurjective (latticeCoeff_surjective a b)

/-- The coordinates of the class of {lean}`v` are the coefficients of the coordinates of {lean}`v`.
-/
@[simp]
theorem piLatticeQuotientEquiv_mk (a b : ℤ)
    (v : piLattice R ι a) (i : ι)
    (m : Finset.Ico a b) :
    piLatticeQuotientEquiv R ι a b (Submodule.Quotient.mk v) i m =
      ((v : ι → R⸨X⸩) i).coeff m := by
  simp [piLatticeQuotientEquiv, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    latticeCoeff_apply]

/-- $`M_N` is free over {lean}`R`, with the basis of its coefficients. -/
instance [Finite ι] (N : ℕ) : Module.Free R (boundedLatticeQuotient R ι N) :=
  .of_equiv (piLatticeQuotientEquiv R ι (-N : ℤ) N).symm

/-- $`M_N` is finite over {lean}`R`. -/
instance [Finite ι] (N : ℕ) : Module.Finite R (boundedLatticeQuotient R ι N) :=
  .equiv (piLatticeQuotientEquiv R ι (-N : ℤ) N).symm

/-- $`M_N` is free of rank $`2N \cdot \#\iota`. -/
theorem finrank_boundedLatticeQuotient [Fintype ι] [StrongRankCondition R] (N : ℕ) :
    Module.finrank R (boundedLatticeQuotient R ι N) = 2 * N * Fintype.card ι := by
  rw [(piLatticeQuotientEquiv R ι (-N : ℤ) N).finrank_eq, ← (LinearEquiv.curry R R ι _).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Int.card_Ico]
  rw [mul_comm]
  congr 1
  omega

/-- Multiplication by $`X^m` shifts the coordinate lattice at {lean}`a` to that at $`a + m`. -/
theorem X_pow_smul_mem_piLattice (a : ℤ) (m : ℕ) {v : ι → R⸨X⸩}
    (hv : v ∈ piLattice R ι a) :
    (PowerSeries.X ^ m : R⟦X⟧) • v ∈ piLattice R ι (a + m) := by
  rw [piLattice, pow_smul_mem_diagonalLattice_iff]
  simpa using hv

/-- A coordinate jet on $`[a,b)` is killed by $`X^m` whenever $`b \le a + m`. -/
theorem X_pow_smul_piLatticeQuotient_eq_zero (a b : ℤ) (m : ℕ) (h : b ≤ a + m)
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) :
    (PowerSeries.X ^ m : R⟦X⟧) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_smul]
    exact piLattice_antitone h (X_pow_smul_mem_piLattice a m v.property)

/-- Multiplication by $`X` shifts the coordinates of a Laurent jet up by one degree. -/
@[simp]
theorem piLatticeQuotientEquiv_X_smul {a b : ℤ}
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype)
    (i : ι) (k : Finset.Ico a b) :
    piLatticeQuotientEquiv R ι a b ((PowerSeries.X : R⟦X⟧) • q) i k =
      if hk : a ≤ (k : ℤ) - 1 then
        piLatticeQuotientEquiv R ι a b q i
          ⟨(k : ℤ) - 1, Finset.mem_Ico.mpr
            ⟨hk, by have := (Finset.mem_Ico.mp k.property).2; omega⟩⟩
      else 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul]
    simp only [piLatticeQuotientEquiv_mk, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def,
      LaurentSeries.coe_algebraMap, ofPowerSeries_X]
    have hc := coeff_single_mul_add (r := (1 : R)) (x := (v : ι → R⸨X⸩) i)
      (b := (1 : ℤ)) (a := (k : ℤ) - 1)
    rw [one_mul, show (k : ℤ) - 1 + 1 = k by omega] at hc
    rw [hc]
    split_ifs with hk
    · rfl
    · exact (mem_lattice_iff.mp (mem_piLattice_iff.mp v.property i)) _ (by omega)

/-- $`M_N` is killed by $`X^{2 N}`. -/
theorem X_pow_smul_boundedLatticeQuotient_eq_zero (N : ℕ) (q : boundedLatticeQuotient R ι N) :
    (PowerSeries.X ^ (2 * N) : R⟦X⟧) • q = 0 :=
  X_pow_smul_piLatticeQuotient_eq_zero (-N : ℤ) N (2 * N) (by omega) q

/-- Every element of a bounded jet is killed by a power of $`X`. -/
theorem boundedLatticeQuotient_exists_X_pow_smul_eq_zero (N : ℕ)
    (w : boundedLatticeQuotient R ι N) :
    ∃ k : ℕ, (PowerSeries.X ^ k : R⟦X⟧) • w = 0 :=
  ⟨2 * N, X_pow_smul_boundedLatticeQuotient_eq_zero N w⟩

variable (N : ℕ)

/-- The bounded jet correspondence, retaining the upper bound in the interval subtype. -/
private noncomputable def jetOrderIso :
    Submodule R⟦X⟧ (boundedLatticeQuotient R ι N) ≃o
      Set.Ici ((piLattice R ι (-N : ℤ)).mapIic
        ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype)) :=
  (Submodule.comapMkQRelIso _).trans ((Submodule.mapIic _).Ici _)

/-- The image of $`\Lambda \cap X^{-N} R[\![X]\!]^{\iota}` in $`M_N`, for a submodule
$`\Lambda \subseteq R(\!(X)\!)^{\iota}`. If
$`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`, this is the
bounded-lattice quotient $`\Lambda / X^{N} R[\![X]\!]^{\iota}`. -/
noncomputable def jetSubmodule (Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)) :
    Submodule R⟦X⟧ (boundedLatticeQuotient R ι N) :=
  (Λ.comap (piLattice R ι (-N : ℤ)).subtype).map
    (Submodule.mkQ _)

/-- The jet image is the image under the quotient map of the restriction to the upper lattice. -/
theorem jetSubmodule_eq (Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)) :
    jetSubmodule N Λ = (Λ.comap (piLattice R ι (-N : ℤ)).subtype).map
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype).mkQ :=
  (rfl)

private theorem jetOrderIso_symm_apply
    (Λ : Set.Ici ((piLattice R ι (-N : ℤ)).mapIic
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype))) :
    (jetOrderIso N).symm Λ = jetSubmodule N Λ.val.val :=
  (rfl)

/-- The preimage in $`X^{-N} R[\![X]\!]^{\iota} \subseteq R(\!(X)\!)^{\iota}` of a submodule of
$`M_N`. -/
noncomputable def jetPreimage (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    Submodule R⟦X⟧ (ι → R⸨X⸩) :=
  (jetOrderIso N W).val.val

/-- The jet preimage is the image in the ambient space of the inverse image under the quotient. -/
theorem jetPreimage_eq (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    jetPreimage N W = (W.comap (Submodule.mkQ _)).map (piLattice R ι (-N : ℤ)).subtype :=
  (rfl)

variable {N}

/-- For $`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda`, the class of {lean}`v` lies in the image of
{lean}`Λ` exactly when $`v \in \Lambda`. -/
@[simp]
theorem mk_mem_jetSubmodule_iff {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)}
    (hΛ : piLattice R ι (N : ℤ) ≤ Λ)
    (v : piLattice R ι (-N : ℤ)) :
    (Submodule.Quotient.mk v : boundedLatticeQuotient R ι N) ∈ jetSubmodule N Λ ↔
      (v : ι → R⸨X⸩) ∈ Λ := by
  rw [jetSubmodule_eq, ← Submodule.mkQ_apply, ← Submodule.mem_comap, Submodule.comap_map_mkQ,
    sup_eq_right.mpr fun w hw ↦ hΛ hw, Submodule.mem_comap, Submodule.subtype_apply]

/-- A vector lies in the preimage of {lean}`W` when it lies in $`X^{-N} R[\![X]\!]^{\iota}` with
class in {lean}`W`. -/
@[simp]
theorem mem_jetPreimage_iff {W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)}
    {v : ι → R⸨X⸩} :
    v ∈ jetPreimage N W ↔
      ∃ hv : v ∈ piLattice R ι (-N : ℤ),
        (Submodule.Quotient.mk ⟨v, hv⟩ : boundedLatticeQuotient R ι N) ∈ W := by
  rw [jetPreimage_eq]
  simp

/-- The preimage of a submodule of $`M_N` lies in $`X^{-N} R[\![X]\!]^{\iota}`. -/
theorem jetPreimage_le (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    jetPreimage N W ≤ piLattice R ι (-N : ℤ) :=
  (jetOrderIso N W).val.property

/-- The preimage of a submodule of $`M_N` contains $`X^{N} R[\![X]\!]^{\iota}`. -/
theorem le_jetPreimage (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    piLattice R ι (N : ℤ) ≤ jetPreimage N W := by
  have h : ((piLattice R ι (-N : ℤ)).mapIic
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype)).val ≤
        jetPreimage N W := (jetOrderIso N W).property
  simpa only [Submodule.coe_mapIic_apply, Submodule.map_comap_subtype,
    inf_eq_right.mpr (piLattice_antitone (by omega : (-N : ℤ) ≤ N))] using h

/-- The image of the preimage of a submodule of $`M_N` is that submodule. -/
@[simp]
theorem jetSubmodule_jetPreimage (W : Submodule R⟦X⟧ (boundedLatticeQuotient R ι N)) :
    jetSubmodule N (jetPreimage N W) = W := by
  simpa only [jetOrderIso_symm_apply, jetPreimage] using (jetOrderIso N).symm_apply_apply W

/-- A submodule between $`X^{N} R[\![X]\!]^{\iota}` and $`X^{-N} R[\![X]\!]^{\iota}` is the preimage
of its image. -/
theorem jetPreimage_jetSubmodule {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)}
    (h₀ : piLattice R ι (N : ℤ) ≤ Λ)
    (h₁ : Λ ≤ piLattice R ι (-N : ℤ)) :
    jetPreimage N (jetSubmodule N Λ) = Λ := by
  let Λ' : Set.Ici ((piLattice R ι (-N : ℤ)).mapIic
      ((piLattice R ι (N : ℤ)).comap (piLattice R ι (-N : ℤ)).subtype)) :=
    ⟨⟨Λ, h₁⟩, by
      exact (Submodule.map_comap_subtype _ _).le.trans (inf_le_right.trans h₀)⟩
  simpa only [jetOrderIso_symm_apply, jetPreimage] using
    congrArg (fun p ↦ p.val.val) ((jetOrderIso N).apply_symm_apply Λ')

section Projectivity

variable [Finite ι] {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)}

/-- For $`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda`, the quotient of $`M_N` by
{lean}`jetSubmodule N Λ` is $`X^{-N} R[\![X]\!]^{\iota} / (\Lambda \cap X^{-N} R[\![X]\!]^{\iota})`.
If also $`\Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`, this is the bounded-lattice quotient
$`X^{-N} R[\![X]\!]^{\iota} / \Lambda`. -/
private noncomputable def quotientJetEquiv
    (h₀ : piLattice R ι (N : ℤ) ≤ Λ) :
    (boundedLatticeQuotient R ι N ⧸ (jetSubmodule N Λ).restrictScalars R) ≃ₗ[R]
      piLattice R ι (-N : ℤ) ⧸
        Λ.comap (piLattice R ι (-N : ℤ)).subtype :=
  (Submodule.Quotient.restrictScalarsEquiv R _).trans
    ((Submodule.quotientQuotientEquivQuotient
      ((piLattice R ι (N : ℤ)).comap
        (piLattice R ι (-N : ℤ)).subtype)
      (Λ.comap (piLattice R ι (-N : ℤ)).subtype)
      fun _ hw ↦ h₀ hw).restrictScalars R)

/-- *Finite projectivity of a bounded lattice.* Let
$`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`. Then {lean}`Λ` is
finitely generated and projective over {lean}`R⟦X⟧` exactly when the quotient of $`M_N` by the image
of {lean}`Λ`, that is $`X^{-N} R[\![X]\!]^{\iota} / \Lambda`, is projective over {lean}`R`. Its
finiteness follows from that of $`M_N`. -/
theorem fg_and_projective_iff_projective_quotient
    (h₀ : piLattice R ι (N : ℤ) ≤ Λ)
    (h₁ : Λ ≤ piLattice R ι (-N : ℤ)) :
    Λ.FG ∧ Module.Projective R⟦X⟧ Λ ↔
      Module.Projective R
        (boundedLatticeQuotient R ι N ⧸ (jetSubmodule N Λ).restrictScalars R) := by
  set F := piLattice R ι (-N : ℤ)
  set Λ₀ := (piLattice R ι (N : ℤ)).comap F.subtype
  set Λ' := Λ.comap F.subtype
  set W := jetSubmodule N Λ
  have hle : Λ₀ ≤ Λ' := fun _ hw ↦ h₀ hw
  let e := quotientJetEquiv h₀
  let eΛ : Λ' ≃ₗ[R⟦X⟧] Λ := Submodule.comapSubtypeEquivOfLe h₁
  have hk (f : F) : (PowerSeries.X ^ (2 * N) : R⟦X⟧) • f ∈ Λ' :=
    h₀ (piLattice_antitone (by omega)
      (X_pow_smul_mem_piLattice (-N : ℤ) (2 * N) f.property))
  have hW : W = Λ'.map Λ₀.mkQ := jetSubmodule_eq N Λ
  constructor
  · rintro ⟨hfg, hproj⟩
    have : Module.Flat R⟦X⟧ Λ' := have := Module.Projective.of_equiv eΛ.symm; inferInstance
    have : Module.Flat R (F ⧸ Λ') := PowerSeries.flat_quotient_of_flat hle hk
    have : Module.Finite R⟦X⟧ Λ := Module.Finite.iff_fg.mpr hfg
    have hW' : W.FG := hW ▸ (Module.Finite.iff_fg.mp (Module.Finite.equiv eΛ.symm)).map _
    have : Module.FinitePresentation R
        (boundedLatticeQuotient R ι N ⧸ W.restrictScalars R) :=
      Module.finitePresentation_of_free_of_surjective _ (W.restrictScalars R).mkQ_surjective
        (by rw [Submodule.ker_mkQ]
            exact PowerSeries.fg_restrictScalars_of_fg_of_forall_X_pow_smul_eq_zero
              (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w) hW')
    have : Module.Flat R (boundedLatticeQuotient R ι N ⧸ W.restrictScalars R) :=
      Module.Flat.of_linearEquiv e
    exact Module.Flat.projective_of_finitePresentation
  · intro hproj
    have : Module.Projective R (F ⧸ Λ') := .of_equiv e
    have : Module.Projective R⟦X⟧ Λ' := PowerSeries.projective_of_projective_quotient hk
    refine ⟨?_, .of_equiv eΛ⟩
    have : Module.FinitePresentation R (boundedLatticeQuotient R ι N ⧸ W.restrictScalars R) :=
      Module.finitePresentation_of_projective _ _
    have hWR : (W.restrictScalars R).FG := by
      simpa using Module.FinitePresentation.fg_ker _ (W.restrictScalars R).mkQ_surjective
    have hΛ₀ : Λ₀.FG := by
      have : Module.Finite R⟦X⟧
          (piLattice R ι (N : ℤ)) :=
        Module.Finite.iff_fg.mpr (fg_diagonalLattice _ _)
      exact Module.Finite.iff_fg.mp (Module.Finite.equiv
        (Submodule.comapSubtypeEquivOfLe (piLattice_antitone (by omega))).symm)
    have hΛ' : Λ'.FG := Submodule.fg_of_fg_map_of_fg_inf_ker Λ₀.mkQ
      (hW ▸ Submodule.FG.of_restrictScalars R hWR)
      (by rwa [Submodule.ker_mkQ, inf_eq_right.mpr hle])
    rw [← inf_eq_right.mpr h₁, ← Submodule.map_comap_subtype]
    exact hΛ'.map _

end Projectivity

end TauCeti.LaurentSeries

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A lattice $`\Lambda \subseteq R(\!(X)\!)^{\iota}` is _bounded by_ {lean}`N` when
$`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`. -/
def IsBounded (N : ℕ) (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) : Prop :=
  piLattice R ι (N : ℤ) ≤ Λ.toSubmodule ∧
    Λ.toSubmodule ≤ piLattice R ι (-N : ℤ)

/-- A lattice is bounded by {lean}`N` exactly when
$`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}`. -/
theorem isBounded_iff {N : ℕ} {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} :
    Λ.IsBounded N ↔
      piLattice R ι (N : ℤ) ≤ Λ.toSubmodule ∧ Λ.toSubmodule ≤ piLattice R ι (-N : ℤ) :=
  Iff.rfl

/-- Increasing the pole-order bound preserves boundedness. -/
theorem IsBounded.mono {N M : ℕ} {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    (hΛ : Λ.IsBounded N) (h : N ≤ M) : Λ.IsBounded M :=
  ⟨(piLattice_antitone (by omega : (N : ℤ) ≤ M)).trans hΛ.1,
    hΛ.2.trans (piLattice_antitone (by omega : -(M : ℤ) ≤ -N))⟩

variable [Finite ι] {N : ℕ}

/-- The power-series submodule attached to an $`X`-stable bounded jet. -/
private noncomputable def jetPowerSeriesSubmodule {N : ℕ}
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) :
    Submodule R⟦X⟧ (boundedLatticeQuotient R ι N) :=
  PowerSeries.submoduleOfXSMulMem
    (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w) W.property.1

/-- The lattice $`\operatorname{jetPreimage}(N, W)` of an $`X`-stable {lean}`R`-submodule
$`W \subseteq M_N` with finite projective quotient. -/
private noncomputable def ofJet
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) :
    ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) :=
  have key := (fg_and_projective_iff_projective_quotient (le_jetPreimage
    (jetPowerSeriesSubmodule W))
    (jetPreimage_le _)).mpr (by
      rw [jetSubmodule_jetPreimage, jetPowerSeriesSubmodule,
        PowerSeries.restrictScalars_submoduleOfXSMulMem]
      exact W.property.2)
  { toSubmodule :=
      jetPreimage N (jetPowerSeriesSubmodule W)
    fg := key.1
    projective := key.2
    span_eq_top := eq_top_iff.mpr <| (span_diagonalLattice _ _).ge.trans
      (Submodule.span_mono (le_jetPreimage _)) }

variable (R ι N) in
/-- *Lattices of bounded pole order are subspaces of finite jets.* The lattices
$`\Lambda \subseteq R(\!(X)\!)^{\iota}` with
$`X^{N} R[\![X]\!]^{\iota} \subseteq \Lambda \subseteq X^{-N} R[\![X]\!]^{\iota}` correspond to the
{lean}`R`-submodules $`W` of $`M_N = X^{-N} R[\![X]\!]^{\iota} / X^{N} R[\![X]\!]^{\iota}` that
multiplication by $`X` preserves and whose quotient is finite projective over {lean}`R`. A lattice
goes to its image in $`M_N` ({forward}`TauCeti.ProjectiveLattice.mk_mem_boundedEquiv_apply_iff`),
and a submodule to its preimage. -/
noncomputable def boundedEquiv :
    {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N} ≃
      {W : Submodule R (boundedLatticeQuotient R ι N) //
        (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
          Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)} where
  toFun Λ := ⟨(jetSubmodule N Λ.val.toSubmodule).restrictScalars R,
    fun _ hw ↦ (jetSubmodule N Λ.val.toSubmodule).smul_mem _ hw,
    (fg_and_projective_iff_projective_quotient Λ.property.1 Λ.property.2).mp
      ⟨Λ.val.fg, Λ.val.projective⟩⟩
  invFun W := ⟨ofJet W, le_jetPreimage _, jetPreimage_le _⟩
  left_inv Λ := Subtype.ext <| toSubmodule_injective <| by
    have h := PowerSeries.submoduleOfXSMulMem_restrictScalars
      (W := jetSubmodule N Λ.val.toSubmodule)
      (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w)
      (fun _ hw ↦ (jetSubmodule N Λ.val.toSubmodule).smul_mem _ hw)
    exact (congrArg (jetPreimage N) h).trans
      (jetPreimage_jetSubmodule Λ.property.1 Λ.property.2)
  right_inv W := Subtype.ext <| by
    simp only [ofJet, jetSubmodule_jetPreimage, jetPowerSeriesSubmodule,
      PowerSeries.restrictScalars_submoduleOfXSMulMem]

/-- The submodule of $`M_N` of a bounded lattice is its image. -/
@[simp]
theorem coe_boundedEquiv_apply (Λ : {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N}) :
    (boundedEquiv R ι N Λ : Submodule R (boundedLatticeQuotient R ι N)) =
      (jetSubmodule N Λ.val.toSubmodule).restrictScalars R :=
  (rfl)

/-- The submodule of $`M_N` of a lattice {lean}`Λ` bounded by {lean}`N` is its image
$`\Lambda / X^{N} R[\![X]\!]^{\iota}`. -/
@[simp↓]
theorem mk_mem_boundedEquiv_apply_iff
    (Λ : {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N})
    (v : piLattice R ι (-N : ℤ)) :
    (Submodule.Quotient.mk v : boundedLatticeQuotient R ι N) ∈ (boundedEquiv R ι N Λ).val ↔
      (v : ι → R⸨X⸩) ∈ Λ.val :=
  mk_mem_jetSubmodule_iff Λ.property.1 v

/-- The lattice of an $`X`-stable submodule of $`M_N` is its preimage. -/
theorem toSubmodule_boundedEquiv_symm_apply
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) :
    ((boundedEquiv R ι N).symm W).val.toSubmodule =
      jetPreimage N (PowerSeries.submoduleOfXSMulMem (W := W.val)
        (fun w _ ↦ boundedLatticeQuotient_exists_X_pow_smul_eq_zero N w)
        W.property.1) :=
  (rfl)

/-- The lattice of an $`X`-stable submodule $`W \subseteq M_N` is its preimage in
$`X^{-N} R[\![X]\!]^{\iota}`.
-/
@[simp]
theorem mem_boundedEquiv_symm_apply_iff
    (W : {W : Submodule R (boundedLatticeQuotient R ι N) //
      (∀ w ∈ W, (PowerSeries.X : R⟦X⟧) • w ∈ W) ∧
        Module.Projective R (boundedLatticeQuotient R ι N ⧸ W)}) {v : ι → R⸨X⸩} :
    v ∈ ((boundedEquiv R ι N).symm W).val ↔
      ∃ hv : v ∈ piLattice R ι (-N : ℤ),
        (Submodule.Quotient.mk ⟨v, hv⟩ : boundedLatticeQuotient R ι N) ∈ W.val := by
  rw [← mem_toSubmodule, toSubmodule_boundedEquiv_symm_apply, mem_jetPreimage_iff]
  simp only [PowerSeries.mem_submoduleOfXSMulMem]

/-- The standard lattice is $`X^{0} R[\![X]\!]^{\iota}`, the lattice
{name}`TauCeti.ProjectiveLattice.diagonal` of the zero cocharacter. -/
private theorem toSubmodule_standard_eq_piLattice_zero :
    (standard R⟦X⟧ R⸨X⸩ ι).toSubmodule = piLattice R ι 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [← diagonal_zero (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)),
    toSubmodule_diagonal, Pi.zero_def]

/-- The lattices bounded by $`0` are the standard lattice only. -/
theorem isBounded_zero_iff {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} :
    Λ.IsBounded 0 ↔ Λ = standard R⟦X⟧ R⸨X⸩ ι := by
  rw [isBounded_iff, ← toSubmodule_inj, toSubmodule_standard_eq_piLattice_zero, Nat.cast_zero,
    neg_zero, le_antisymm_iff, and_comm]

/-- *Every lattice has bounded pole order.* A finite projective lattice in $`R(\!(X)\!)^{\iota}` is
bounded by some $`N`: it is commensurable with the standard lattice. -/
theorem exists_isBounded (Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) : ∃ N, Λ.IsBounded N := by
  have hX := IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)
  have hstd := toSubmodule_standard_eq_piLattice_zero (R := R) (ι := ι)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
    Λ.exists_smul_mem (Submonoid.powers PowerSeries.X) (standard R⟦X⟧ R⸨X⸩ ι)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ :=
    (standard R⟦X⟧ R⸨X⸩ ι).exists_smul_mem (Submonoid.powers PowerSeries.X) Λ
  have hb' : (b : ℤ) ≤ (max a b : ℕ) := by omega
  have ha' : -((max a b : ℕ) : ℤ) ≤ 0 - a := by omega
  refine ⟨max a b, isBounded_iff.mpr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩⟩
  · -- `v = X ^ b • w` with `w = X ^ (-b) • v` in the standard lattice.
    let u := hX.unit ^ b
    let w : ι → R⸨X⸩ := u⁻¹ • v
    have hw : (PowerSeries.X ^ b : R⟦X⟧) • w = v := by
      simpa only [u, w, Units.smul_def, Units.val_pow_eq_pow_val, hX.unit_spec,
        ← map_pow, algebraMap_smul] using smul_inv_smul u v
    rw [← hw]
    refine hb w (mem_toSubmodule.mp (hstd ▸ ?_))
    have hv' := piLattice_antitone hb' hv
    rw [← hw, pow_smul_mem_diagonalLattice_iff] at hv'
    simpa using hv'
  · have hv' := (pow_smul_mem_diagonalLattice_iff hX (fun _ : ι ↦ (0 : ℤ)) a).mp
      (hstd ▸ mem_toSubmodule.mpr (ha v hv))
    exact piLattice_antitone ha' hv'

end TauCeti.ProjectiveLattice
