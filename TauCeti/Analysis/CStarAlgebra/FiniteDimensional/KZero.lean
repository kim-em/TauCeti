/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Order
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Pi
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Stability
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K_0` of a finite direct sum of full matrix algebras

Let $`F = \prod_i \operatorname{CStarMatrix}(n(i), n(i), \mathbb{C})` be a finite direct sum of full
complex matrix algebras with nonempty blocks. Its $`K_0`-group is $`\mathbb{Z}^{\iota}` in
_minimal-projection coordinates_: the isomorphism
$`\operatorname{cstarMatrixPiRankEquiv}(n) : K_0(F) \simeq_{+} (\iota \to \mathbb{Z})` sends the
class of a matrix projection $`P` over $`F` to the family of ranks of its blocks, the $`i`-th block
being $`P` evaluated in the $`i`-th summand and flattened to a scalar matrix. A minimal projection
of the $`i`-th summand has coordinates {name}`Pi.single` $`i` $`1`. For a single full matrix algebra
the same coordinate is
$`\operatorname{cstarMatrixRankEquiv}(m) : K_0(\operatorname{CStarMatrix}(m, m, \mathbb{C})) \simeq_{+} \mathbb{Z}`,
the rank of the flattening.

Under these isomorphisms the ordered $`K_0`-group of $`F`, with its scale and its order unit, is the
simplicial group $`\mathbb{Z}^{\iota}` with the scale given by the block sizes:

* the class $`[1]` of the unit has coordinates $`(\operatorname{card} (n i))_i`;
* the positive cone $`K_0(F)^+` is $`\mathbb{N}^{\iota}`, the families with nonnegative coordinates;
* the scale $`\Sigma(F)`, the classes of projections of $`F` itself, is the box of families $`r`
  with $`0 \le r_i \le \operatorname{card}(n(i))`.

These coordinates are the ones in which the $`K_0`-map of a $`\star`-homomorphism between such
algebras is its multiplicity matrix. The module-theoretic counterpart for the algebraic $`K_0` of a
finite product of matrix rings over division rings is
{name (scope := "TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Semisimple")}`TauCeti.KZero.piMatrixRankEquiv`;
here the coordinates are computed on projections, in terms of which the positive cone and the scale
of {name}`TauCeti.ProjectionKZero` are defined.

## Main definitions

* {forward}`TauCeti.ProjectionKZero.cstarMatrixRankEquiv` $`m`:
  $`K_0(\operatorname{CStarMatrix}(m, m, \mathbb{C})) \simeq_{+} \mathbb{Z}`.
* {forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv` $`n`:
  $`K_0(\prod_i \operatorname{CStarMatrix}(n(i), n(i), \mathbb{C})) \simeq_{+} (\iota \to \mathbb{Z})`.

## Main statements

* {forward}`TauCeti.ProjectionKZero.cstarMatrixRankEquiv_of_mk`,
  {forward}`TauCeti.ProjectionKZero.cstarMatrixRankEquiv_orderUnit`,
  {forward}`TauCeti.ProjectionKZero.mem_positiveCone_iff_cstarMatrixRankEquiv_nonneg` and
  {forward}`TauCeti.ProjectionKZero.mem_scale_iff_cstarMatrixRankEquiv_mem_Icc`: for a single block,
  the coordinate is the rank of the flattening, $`[1]` is $`\operatorname{card} m`,
  $`K_0(M_m)^+ = \mathbb{N}` and $`\Sigma(M_m) = [0, \operatorname{card} m]`.
* {forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk`: the coordinates of the class of a
  matrix projection are the ranks of its flattened blocks.
* {forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_fin_one`: for a projection of $`F`
  written as a $`1 \times 1` matrix, the coordinates are the ranks of its blocks.
* {forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_single` and
  {forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_symm_single`: a minimal projection of the
  $`i`-th summand has coordinates {name}`Pi.single` $`i` $`1`.
* {forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_orderUnit`: $`[1]` has coordinates the
  block sizes.
* {forward}`TauCeti.ProjectionKZero.mem_positiveCone_iff_cstarMatrixPiRankEquiv_nonneg`:
  $`K_0(F)^+ = \mathbb{N}^{\iota}`.
* {forward}`TauCeti.ProjectionKZero.mem_scale_iff_cstarMatrixPiRankEquiv_mem_Icc`: $`\Sigma(F)` is
  the box $`[0, (\operatorname{card} (n i))_i]`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, _An Introduction to K-Theory for C⋆-Algebras_,
  Cambridge University Press (2000), Chapters 3 and 7.
* M. Rørdam, _Classification of Nuclear C⋆-Algebras_, Encyclopaedia of Mathematical Sciences 126,
  Springer (2002), Section 1.1.
-/

public section

open Matrix Algebra

namespace TauCeti.ProjectionKZero

section Block

variable (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m]

/-- *$`K_0` of a full matrix algebra*:
$`K_0(\operatorname{CStarMatrix}(m, m, \mathbb{C})) \simeq_{+} \mathbb{Z}`, sending the class of a
matrix projection to the rank of its flattening
({forward}`TauCeti.ProjectionKZero.cstarMatrixRankEquiv_of_mk`), through
$`K_0(\operatorname{CStarMatrix}(m, m, \mathbb{C})) \cong K_0(\operatorname{Matrix}(m, m, \mathbb{C})) \cong K_0(\mathbb{C}) \cong \mathbb{Z}`.
-/
noncomputable def cstarMatrixRankEquiv : ProjectionKZero (CStarMatrix m m ℂ) ≃+ ℤ :=
  (mapEquiv (CStarMatrix.ofMatrixStarAlgEquiv (n := m) (A := ℂ)).symm.toStarRingEquiv).trans
    ((cornerEquiv (Classical.arbitrary m)).symm.trans (rankAddEquiv ℂ))

variable {m}

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `TauCeti.ProjectionKZero.map_of_mk`.
/-- The coordinate of the class of a matrix projection {lean}`P` over {lean}`CStarMatrix m m ℂ` is
the rank of {lean}`P` flattened to a scalar matrix indexed by $`k \times m`. -/
theorem cstarMatrixRankEquiv_of_mk {k : Type*} [Fintype k] {P : Matrix k k (CStarMatrix m m ℂ)}
    (hP : IsStarProjection P) :
    cstarMatrixRankEquiv m (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) =
      (comp k k m m ℂ (P.map CStarMatrix.ofMatrix.symm)).rank := by
  rw [cstarMatrixRankEquiv, AddEquiv.trans_apply, mapEquiv_apply, map_of_mk, AddEquiv.trans_apply,
    cornerEquiv_symm_of, ProjectionMonoid.cornerEquiv_symm_mk, rankAddEquiv_of_mk]
  -- `CStarMatrix.ofMatrixStarAlgEquiv` is `CStarMatrix.ofMatrix` bundled, by definition
  -- (`CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv` is proved by `rfl`).
  rfl

/-- The coordinate of the class of a projection of {lean}`CStarMatrix m m ℂ`, written as a
$`1 \times 1` matrix {lean}`P`, is its rank. -/
theorem cstarMatrixRankEquiv_of_mk_fin_one {P : Matrix (Fin 1) (Fin 1) (CStarMatrix m m ℂ)}
    (hP : IsStarProjection P) :
    cstarMatrixRankEquiv m (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) =
      (CStarMatrix.ofMatrix.symm (P 0 0)).rank := by
  rw [cstarMatrixRankEquiv_of_mk]
  -- Flattening a `1 × 1` block matrix is reindexing its only entry along `Fin 1 × m ≃ m`.
  have h : comp (Fin 1) (Fin 1) m m ℂ (P.map CStarMatrix.ofMatrix.symm) =
      (CStarMatrix.ofMatrix.symm (P 0 0)).submatrix (Equiv.uniqueProd m (Fin 1))
        (Equiv.uniqueProd m (Fin 1)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero c]
    simp
  rw [h, rank_submatrix]

/-- The class $`[1]` of the unit has coordinate the block size $`\operatorname{card} m`. -/
@[simp]
theorem cstarMatrixRankEquiv_orderUnit :
    cstarMatrixRankEquiv m (orderUnit (CStarMatrix m m ℂ)) = Fintype.card m := by
  rw [orderUnit_def, cstarMatrixRankEquiv_of_mk_fin_one, Matrix.one_apply_eq]
  exact congrArg Nat.cast (rank_one (n := m) (R := ℂ))

/-- *The scale.* An element of $`K_0(\operatorname{CStarMatrix}(m, m, \mathbb{C}))` is the class of
a projection of the algebra itself exactly when its coordinate lies between $`0` and the block size:
$`\Sigma(M_m)` is $`[0, \operatorname{card} m]`. -/
theorem mem_scale_iff_cstarMatrixRankEquiv_mem_Icc {x : ProjectionKZero (CStarMatrix m m ℂ)} :
    x ∈ scale _ ↔ cstarMatrixRankEquiv m x ∈ Set.Icc 0 (Fintype.card m : ℤ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, hle⟩ ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_scale_iff.1 hx
    rw [cstarMatrixRankEquiv_of_mk_fin_one]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (rank_le_card_width _)⟩
  · -- Realize the coordinate by a diagonal projection of that rank.
    obtain ⟨p, hp, hrank⟩ := exists_isStarProjection_rank_eq (K := ℂ) (Int.toNat_le.2 hle)
    have ha : IsStarProjection (CStarMatrix.ofMatrix p) :=
      CStarMatrix.isStarProjection_ofMatrix_iff.2 hp
    refine mem_scale_iff.2 ⟨_, ha.map (Matrix.singleNonUnitalStarRingHom _ (0 : Fin 1)),
      (cstarMatrixRankEquiv m).injective ?_⟩
    rw [cstarMatrixRankEquiv_of_mk_fin_one, Matrix.singleNonUnitalStarRingHom_apply,
      Matrix.single_apply_same, Equiv.symm_apply_apply, hrank, Int.toNat_of_nonneg h0]

/-- *The positive cone.* An element of $`K_0(\operatorname{CStarMatrix}(m, m, \mathbb{C}))` lies in
the positive cone exactly when its coordinate is nonnegative: $`K_0(M_m)^+ = \mathbb{N}`. -/
theorem mem_positiveCone_iff_cstarMatrixRankEquiv_nonneg
    {x : ProjectionKZero (CStarMatrix m m ℂ)} :
    x ∈ positiveCone _ ↔ 0 ≤ cstarMatrixRankEquiv m x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, P, hP, rfl⟩ := mem_positiveCone_iff_exists_mk.1 hx
    rw [cstarMatrixRankEquiv_of_mk]
    exact Int.natCast_nonneg _
  · -- `x` is `xₘ` copies of the element with coordinate `1`, the class of a rank-one projection.
    have h1 : (cstarMatrixRankEquiv m).symm 1 ∈ scale _ := by
      rw [mem_scale_iff_cstarMatrixRankEquiv_mem_Icc, AddEquiv.apply_symm_apply]
      exact ⟨zero_le_one, Int.ofNat_le.2 Fintype.card_pos⟩
    have hx' : x = (cstarMatrixRankEquiv m x).toNat • (cstarMatrixRankEquiv m).symm 1 := by
      rw [← map_nsmul, nsmul_one, Int.toNat_of_nonneg hx, AddEquiv.symm_apply_apply]
    rw [hx']
    exact nsmul_mem (scale_subset_positiveCone h1) _

end Block

variable {ι : Type*} [DecidableEq ι] {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- The $`1 \times 1` matrix over {lean}`∀ i, CStarMatrix (n i) (n i) ℂ` whose entry is the minimal
projection {lean}`Matrix.single p p 1` of the {lean}`i`-th summand is a projection. -/
theorem isStarProjection_single_piSingle_single (i : ι) (p : n i) :
    IsStarProjection (Matrix.single (0 : Fin 1) (0 : Fin 1)
      (Pi.single i (CStarMatrix.ofMatrix (Matrix.single p p (1 : ℂ))) :
        ∀ i, CStarMatrix (n i) (n i) ℂ)) := by
  have he : IsStarProjection (CStarMatrix.ofMatrix (Matrix.single p p (1 : ℂ))) :=
    CStarMatrix.isStarProjection_ofMatrix_iff.2
      ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint, star_eq_conjTranspose]⟩
  rw [← Matrix.singleNonUnitalStarRingHom_apply,
    ← NonUnitalStarAlgHom.single_apply (R := ℂ) (A := fun i ↦ CStarMatrix (n i) (n i) ℂ)]
  exact (he.map _).map _

variable [Fintype ι] [∀ i, Nonempty (n i)]

variable (n) in
/-- *$`K_0` of a finite direct sum of full matrix algebras* in minimal-projection coordinates:
$`K_0(\prod_i \operatorname{CStarMatrix}(n(i), n(i), \mathbb{C})) \simeq_{+} (\iota \to \mathbb{Z})`,
sending the class of a matrix projection to the family of the ranks of its flattened blocks
({forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk`). A minimal projection of the
$`i`-th summand has coordinates {name}`Pi.single` $`i` $`1`
({forward}`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_single`). -/
noncomputable def cstarMatrixPiRankEquiv :
    ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ) ≃+ (ι → ℤ) :=
  (piEquiv _).trans (AddEquiv.piCongrRight fun i ↦ cstarMatrixRankEquiv (n i))

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `TauCeti.ProjectionKZero.map_of_mk`.
/-- The {lean}`i`-th coordinate of the class of a matrix projection {lean}`P` over
{lean}`∀ i, CStarMatrix (n i) (n i) ℂ` is the rank of the {lean}`i`-th block of {lean}`P`, flattened
to a scalar matrix indexed by {lean}`k × n i`. -/
theorem cstarMatrixPiRankEquiv_of_mk {k : Type*} [Fintype k]
    {P : Matrix k k (∀ i, CStarMatrix (n i) (n i) ℂ)} (hP : IsStarProjection P) (i : ι) :
    cstarMatrixPiRankEquiv n (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) i =
      (comp k k (n i) (n i) ℂ (P.map fun x ↦ CStarMatrix.ofMatrix.symm (x i))).rank := by
  rw [cstarMatrixPiRankEquiv, AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, piEquiv_of_mk,
    cstarMatrixRankEquiv_of_mk, Matrix.map_map]
  simp only [Function.comp_def, NonUnitalStarRingHom.eval_apply]

/-- The {lean}`i`-th coordinate of the class of a projection of
{lean}`∀ i, CStarMatrix (n i) (n i) ℂ`, written as a $`1 \times 1` matrix {lean}`P`, is the rank of
its {lean}`i`-th block. -/
theorem cstarMatrixPiRankEquiv_of_mk_fin_one
    {P : Matrix (Fin 1) (Fin 1) (∀ i, CStarMatrix (n i) (n i) ℂ)} (hP : IsStarProjection P)
    (i : ι) :
    cstarMatrixPiRankEquiv n (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) i =
      (CStarMatrix.ofMatrix.symm (P 0 0 i)).rank := by
  rw [cstarMatrixPiRankEquiv, AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, piEquiv_of_mk,
    cstarMatrixRankEquiv_of_mk_fin_one, Matrix.map_apply, NonUnitalStarRingHom.eval_apply]

/-- A minimal projection {lean}`Matrix.single p p 1` of the {lean}`i`-th summand has coordinates
{name}`Pi.single` $`i` $`1`. -/
theorem cstarMatrixPiRankEquiv_of_mk_single (i : ι) (p : n i) :
    cstarMatrixPiRankEquiv n (GrothendieckAddGroup.of (ProjectionMonoid.mk _
      (isStarProjection_single_piSingle_single i p))) = Pi.single i 1 := by
  ext j
  rw [cstarMatrixPiRankEquiv_of_mk_fin_one, Matrix.single_apply_same]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same, Equiv.symm_apply_apply, ← diagonal_single,
      rank_diagonal]
    simp [Pi.single_apply]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, Nat.cast_eq_zero]
    exact rank_zero

-- Not `@[simp]`: the minimal projection `Matrix.single p p 1` on the right-hand side is not
-- determined by the left-hand side, since `p` does not occur there.
/-- The element with coordinates {name}`Pi.single` $`i` $`1` is the class of any minimal projection
{lean}`Matrix.single p p 1` of the {lean}`i`-th summand. -/
theorem cstarMatrixPiRankEquiv_symm_single (i : ι) (p : n i) :
    (cstarMatrixPiRankEquiv n).symm (Pi.single i 1) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk _
        (isStarProjection_single_piSingle_single i p)) :=
  (AddEquiv.symm_apply_eq _).2 (cstarMatrixPiRankEquiv_of_mk_single i p).symm

/-- The class $`[1]` of the unit has coordinates the block sizes $`(\operatorname{card} (n i))_i`.
-/
@[simp]
theorem cstarMatrixPiRankEquiv_orderUnit :
    cstarMatrixPiRankEquiv n (orderUnit (∀ i, CStarMatrix (n i) (n i) ℂ)) =
      fun i ↦ (Fintype.card (n i) : ℤ) := by
  ext i
  rw [orderUnit_def, cstarMatrixPiRankEquiv_of_mk_fin_one, Matrix.one_apply_eq, Pi.one_apply]
  exact congrArg Nat.cast (rank_one (n := n i) (R := ℂ))

/-- *The positive cone.* An element of
$`K_0(\prod_i \operatorname{CStarMatrix}(n(i), n(i), \mathbb{C}))` lies in the positive cone exactly
when all its coordinates are nonnegative: $`K_0(F)^+ = \mathbb{N}^{\iota}`. -/
theorem mem_positiveCone_iff_cstarMatrixPiRankEquiv_nonneg
    {x : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ)} :
    x ∈ positiveCone _ ↔ 0 ≤ cstarMatrixPiRankEquiv n x := by
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, P, hP, rfl⟩ := mem_positiveCone_iff_exists_mk.1 hx
    rw [cstarMatrixPiRankEquiv_of_mk, Pi.zero_apply]
    exact Int.natCast_nonneg _
  · -- `x` is the sum over `i` of `xᵢ` copies of a minimal projection of the `i`-th summand.
    have hx' : x = ∑ i, (cstarMatrixPiRankEquiv n x i).toNat •
        GrothendieckAddGroup.of (ProjectionMonoid.mk _
          (isStarProjection_single_piSingle_single i (Classical.arbitrary (n i)))) := by
      apply (cstarMatrixPiRankEquiv n).injective
      simp_rw [map_sum, map_nsmul, cstarMatrixPiRankEquiv_of_mk_single]
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun c _ hc ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hc.symm, smul_zero]) (by simp)]
      simp [Int.toNat_of_nonneg (hx j)]
    rw [hx']
    exact sum_mem fun i _ ↦ nsmul_mem (of_mk_mem_positiveCone _) _

/-- *The scale.* An element of $`K_0(\prod_i \operatorname{CStarMatrix}(n(i), n(i), \mathbb{C}))` is
the class of a projection of the algebra itself exactly when its coordinates lie between $`0` and
the block sizes: $`\Sigma(F)` is the box $`[0, (\operatorname{card} (n i))_i]`. -/
theorem mem_scale_iff_cstarMatrixPiRankEquiv_mem_Icc
    {x : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ)} :
    x ∈ scale _ ↔
      cstarMatrixPiRankEquiv n x ∈ Set.Icc 0 fun i ↦ (Fintype.card (n i) : ℤ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, hle⟩ ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_scale_iff.1 hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [cstarMatrixPiRankEquiv_of_mk_fin_one, Pi.zero_apply]
      exact Int.natCast_nonneg _
    · rw [cstarMatrixPiRankEquiv_of_mk_fin_one]
      exact Int.ofNat_le.2 (rank_le_card_width _)
  · -- Realize each coordinate by a diagonal projection of that rank in its summand.
    choose p hp hrank using fun i ↦ exists_isStarProjection_rank_eq (K := ℂ)
      (Int.toNat_le.2 (hle i) : _ ≤ Fintype.card (n i))
    have ha : IsStarProjection (fun i ↦ CStarMatrix.ofMatrix (p i) :
        ∀ i, CStarMatrix (n i) (n i) ℂ) :=
      ⟨funext fun i ↦ (CStarMatrix.isStarProjection_ofMatrix_iff.2 (hp i)).isIdempotentElem,
        funext fun i ↦ (CStarMatrix.isStarProjection_ofMatrix_iff.2 (hp i)).isSelfAdjoint⟩
    refine mem_scale_iff.2 ⟨_, ha.map (Matrix.singleNonUnitalStarRingHom _ (0 : Fin 1)),
      (cstarMatrixPiRankEquiv n).injective (funext fun i ↦ ?_)⟩
    rw [cstarMatrixPiRankEquiv_of_mk_fin_one, Matrix.singleNonUnitalStarRingHom_apply,
      Matrix.single_apply_same, Equiv.symm_apply_apply, hrank, Int.toNat_of_nonneg (h0 i)]

end TauCeti.ProjectionKZero
