/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
public import TauCeti.Topology.Algebra.Group.FiniteType
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
import TauCeti.Topology.Algebra.GroupAction.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of definite quotients and finiteness of classes

Let $`E` be a CM field, $`V = (J, x)` a hermitian space with an adelic frame of signs
$`(1, \ldots, 1)`, $`G = G_{\infty} \times G_f` the adelic unitary group, $`\Gamma_V` the rational
points of $`V` in $`G` and $`\Gamma_{V,f}` their image in $`G_f`. This file proves that
$`\Gamma_V \backslash G` and $`\Gamma_{V,f} \backslash G_f` are compact, and so that
$`(\Gamma_{V,f}, K)` has finite type for every compact open subgroup $`K` of $`G_f`: there are
finitely many classes $`\Gamma_{V,f} g K`, each with a finite stabiliser.

The argument is one direction of the compactness criterion of Mahler and Godement, proved for any
signs in
{name}`TauCeti.FramedHermitianSpace.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem`:
the points $`g` whose moved lattice has a basis of bounded length lie in $`\Gamma_V C` for one
compact set $`C`. For the signs $`(1, \ldots, 1)` the lattice contains its hermitian dual, and the
length of a short basis is bounded independently of $`g`
({name}`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_norm_traceCoords_sq_le`).

## Main results

* {forward}`TauCeti.FramedHermitianSpace.exists_isCompact_rationalPoints_mul_eq_univ` and
  {forward}`TauCeti.FramedHermitianSpace.exists_isCompact_finiteRationalPoints_mul_eq_univ`: some
  compact set has $`\Gamma_V`-translates covering $`G`, and $`\Gamma_{V,f}`-translates covering
  $`G_f`.
* {forward}`TauCeti.FramedHermitianSpace.compactSpace_quotient_finiteRationalPoints` and
  {forward}`TauCeti.FramedHermitianSpace.compactSpace_quotient_rationalPoints`: the coset spaces are
  compact.
* {forward}`TauCeti.FramedHermitianSpace.hasFiniteType_finiteRationalPoints`: $`(\Gamma_{V,f}, K)`
  has finite type for every compact open $`K`, in particular for every level.

## References

* A. Borel, _Some finiteness properties of adele groups over number fields_, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

The statements follow the source's Mahler criterion, the source's compactness lemma for bounded
frames, the source's cocompactness lemma for definite spaces, the source's cocompactness lemma for
the finite part and the source's finite-type lemma for levels in
[src/Lib/Adelic/Reduction/DefiniteClassSums.lean][DefiniteClassSums] of
leanprover-community/riemann-hypothesis at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). For the signs $`(1, \ldots, 1)` the short bases come from
{name}`TauCeti.FramedHermitianSpace.exists_basis_traceCoords_sq_le_discr_relIndex` instead of the
short bases of the first minimum used there, so compactness holds without a height bound.

[DefiniteClassSums]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Reduction/DefiniteClassSums.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-! ### Compactness of the definite quotients -/

/-- *Mahler's criterion for definite spaces.* For a space {lean}`V` of signs $`(1, \ldots, 1)` there
is a compact set $`C \subseteq G` whose left translates by $`\Gamma_V` cover $`G`. -/
theorem exists_isCompact_rationalPoints_mul_eq_univ (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (adelicUnitaryGroup E (1 : ι → ℤˣ)), IsCompact C ∧
      (V.rationalPoints : Set (adelicUnitaryGroup E (1 : ι → ℤˣ))) * C = Set.univ := by
  set B : ℝ := (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
    (((discr E).natAbs : ℝ) ^ 2) ^ ((finrank ℚ E : ℝ)⁻¹)
  obtain ⟨C, hC, hmem⟩ := V.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem √B
  refine ⟨C, hC, Set.eq_univ_of_forall fun g ↦ ?_⟩
  -- Every moved space has a basis of bounded trace length, the bound not depending on the frame.
  obtain ⟨b, hb⟩ := (MulOpposite.op g • V).exists_basis_mem_lattice_norm_traceCoords_sq_le
  -- Lengths are at most trace lengths, which are `√2` times larger.
  have hlen (j : ι) : (MulOpposite.op g • V).vectorLength (b j) ≤ √B := by
    have h2 := (hb j).2
    rw [norm_traceCoords, mul_pow, Real.sq_sqrt zero_le_two] at h2
    exact Real.le_sqrt_of_sq_le
      (by nlinarith [sq_nonneg ((MulOpposite.op g • V).vectorLength (b j))])
  obtain ⟨γ, hγ, hγg⟩ := hmem g b fun j ↦ ⟨(hb j).1, hlen j⟩
  exact ⟨γ⁻¹, inv_mem hγ, γ * g, hγg, inv_mul_cancel_left _ _⟩

/-- *Mahler's criterion for definite spaces, finite part.* For a space {lean}`V` of signs
$`(1, \ldots, 1)` there is a compact set $`C \subseteq G_f` whose left translates by $`\Gamma_{V,f}`
cover $`G_f`. -/
theorem exists_isCompact_finiteRationalPoints_mul_eq_univ
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (finiteAdelicUnitaryGroup E ι), IsCompact C ∧
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) * C = Set.univ := by
  -- Take the image of the compact set of the full group.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ
  refine ⟨adelicUnitaryGroup.finitePart E 1 '' C,
    hC.image (adelicUnitaryGroup.continuous_finitePart 1), Set.eq_univ_of_forall fun h ↦ ?_⟩
  obtain ⟨γ, hγ, c, hc, hγc⟩ := hΓC.ge (Set.mem_univ (adelicUnitaryGroup.ofFinite E 1 h))
  rw [finiteRationalPoints_eq_map]
  refine ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨c, hc, rfl⟩, ?_⟩
  beta_reduce at hγc ⊢
  rw [← map_mul, hγc]
  exact adelicUnitaryGroup.finitePart_ofFinite h

/-- *Compactness of the definite quotient.* For a space {lean}`V` of signs $`(1, \ldots, 1)`, the
coset space $`G / \Gamma_V` is compact. -/
instance compactSpace_quotient_rationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (adelicUnitaryGroup E (1 : ι → ℤˣ) ⧸ V.rationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv ?_
  simpa only [_root_.mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg (·⁻¹) hΓC

/-- *Compactness of the finite definite quotient.* For a space {lean}`V` of signs $`(1, \ldots, 1)`,
the coset space $`G_f / \Gamma_{V,f}` is compact. -/
instance compactSpace_quotient_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_finiteRationalPoints_mul_eq_univ
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv ?_
  simpa only [_root_.mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg (·⁻¹) hΓC

/-- *Finiteness of classes for definite spaces.* For a space {lean}`V` of signs $`(1, \ldots, 1)`
and a compact open subgroup {lean}`K` of $`G_f`, the pair $`(\Gamma_{V,f}, K)` has finite type:
there are finitely many classes $`\Gamma_{V,f} g K`, and every stabiliser
$`\Gamma_{V,f} \cap g K g^{-1}` is finite. -/
theorem hasFiniteType_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK_open : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) :
    HasFiniteType V.finiteRationalPoints K :=
  V.finiteRationalPoints.hasFiniteType_of_compactSpace_quotient K hK_open hK_compact

end TauCeti.FramedHermitianSpace

namespace TauCeti.IsUnitaryLevel

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- For a space {lean}`V` of signs $`(1, \ldots, 1)` and a level {lean}`K`, the pair
$`(\Gamma_{V,f}, K)` has finite type. -/
theorem hasFiniteType_finiteRationalPoints {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalPoints K :=
  V.hasFiniteType_finiteRationalPoints hK.isOpen hK.isCompact

end TauCeti.IsUnitaryLevel
