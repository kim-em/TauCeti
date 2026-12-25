/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
-- Non-public: proof-only imports for quotient ideal arithmetic, residue fields, block charpolys,
-- residual irreducible charpolys, diagonal unipotent factorizations, congruence kernels,
-- transvections, matrix ideal-entry closure, and valuation-subring Smith normal form.
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.ResidueField
import TauCeti.LinearAlgebra.Matrix.Diagonal.Factorization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence trace homomorphisms for $`\operatorname{GL}_n`

Over a commutative ring $`R`, an ideal $`I`, a square matrix $`b \in M_n(R)`, and an additive
homomorphism $`u` from $`R / I^2` to $`M`, the map
$`g \mapsto \operatorname{ofAdd}(u(\operatorname{mk}_{I^2}(\operatorname{tr}(b (g - 1)))))`
is a group homomorphism from $`\ker(\operatorname{GL}_n(R) \to \operatorname{GL}_n(R / I))` to
{forward_lean}`Multiplicative M` that vanishes on the squared congruence kernel
$`\ker(\operatorname{GL}_n(R) \to \operatorname{GL}_n(R / I^2))`.

When $`O` is a valuation subring of a field $`K` and $`b` has irreducible characteristic polynomial
modulo the maximal ideal of $`O`, every nonzero singular matrix $`\varepsilon` over $`K` admits a
congruence element $`g` of the form $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` with
prescribed trace $`\operatorname{tr}(b (g - 1)) = a` for any $`a \in I`. When the residue field of
$`O` is finite, such a matrix $`b` exists in every positive dimension $`N`, so any $`u` nontrivial
at $`a \in I` yields a level-$`I` congruence homomorphism trivial at level $`I^2` that is nontrivial
on elements of the form $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` for every nonzero
singular matrix $`\varepsilon` (and in particular on the unipotent radical
$`1 + \varepsilon M_N(K) (1 - \varepsilon)` associated to every nontrivial idempotent
$`\varepsilon \ne 0, 1`).

## Main definitions

* {forward}`Matrix.GeneralLinearGroup.congruenceTraceHom`: the trace homomorphism on the congruence
  kernel $`\ker(\operatorname{GL}_n(R) \to \operatorname{GL}_n(R / I))` induced by $`b \in M_n(R)`
  and $`u` from $`R / I^2` to $`M`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.congruenceTraceHom_eq_one_of_mem_ker_sq`:
  {forward (full := Matrix.GeneralLinearGroup.congruenceTraceHom)}`congruenceTraceHom` is trivial on
  the $`I^2`-congruence kernel.
* {forward}`ValuationSubring.exists_congruence_unipotent_trace_eq`: given $`b` with irreducible
  residual characteristic polynomial, $`a \in I`, and a nonzero non-unit $`\varepsilon \in M_n(K)`,
  some element $`g` of the $`I`-congruence kernel has the form
  $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` and satisfies
  $`\operatorname{tr}(b (g - 1)) = a`.
* {forward}`ValuationSubring.exists_cuspidal_congruence_hom`: over a valuation subring with finite
  residue field, any $`a \in I` and an additive homomorphism $`u` from $`O / I^2` to $`M` with
  $`u a \ne 0` yield a congruence homomorphism trivial on the $`I^2`-congruence kernel and
  nontrivial on elements of the form $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` for every
  nonzero non-unit $`\varepsilon` (in particular on the unipotent radical
  $`1 + \varepsilon M_N(K) (1 - \varepsilon)` for every nontrivial idempotent
  $`\varepsilon \ne 0, 1`).

## Provenance

Adapts the source's lemma producing elements of the form $`1 + \varepsilon Y (1 - \varepsilon)` with
nonvanishing trace and the source's cuspidal-type existence theorem from
[src/Lib/GaloisRep/Main/CuspidalTypes.lean][CuspidalTypes] in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`,
commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the
source's local field type at a place $`w` and complex characters to an arbitrary valuation subring
$`O` of $`K`, arbitrary ideal $`I`, arbitrary additive target $`M`, and arbitrary nonzero singular
matrices $`\varepsilon`.

[CuspidalTypes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/CuspidalTypes.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {R n M : Type*} [CommRing R] [Fintype n] [DecidableEq n] [AddCommGroup M]

/-- The group homomorphism on the {lean}`I`-congruence kernel of {lean}`GL n R` sending $`g` to
$`u(\operatorname{mk}_{I^2}(\operatorname{tr}(b (g - 1))))`. Because $`(x - 1)(y - 1)` has all
entries in $`I^2`, the quadratic error term vanishes in $`R / I^2`. -/
def congruenceTraceHom (I : Ideal R) (b : Matrix n n R) (u : R ⧸ I ^ 2 →+ M) :
    (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* Multiplicative M :=
  MonoidHom.mk'
    (fun g ↦ Multiplicative.ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace)))
    fun x y ↦ by
      have hx := (mem_ker_map_quotientMk_iff I).mp x.prop
      have hy := (mem_ker_map_quotientMk_iff I).mp y.prop
      have hxy : (x * y).val.val - 1 =
          (x.val.val - 1) + (y.val.val - 1) + (x.val.val - 1) * (y.val.val - 1) := by
        simp only [Subgroup.coe_mul, Units.val_mul]
        noncomm_ring
      have h_quad : (b * ((x.val.val - 1) * (y.val.val - 1))).trace ∈ I ^ 2 := by
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [sq]
        exact Matrix.mul_apply_mem_left (Matrix.mul_apply_mem_mul hx hy) b i i
      have h_zero : Ideal.Quotient.mk (I ^ 2)
          (b * ((x.val.val - 1) * (y.val.val - 1))).trace = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h_quad
      simp only [hxy, mul_add, trace_add, map_add, h_zero, add_zero, ofAdd_add]

@[simp]
theorem congruenceTraceHom_apply (I : Ideal R) (b : Matrix n n R) (u : R ⧸ I ^ 2 →+ M)
    (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker) :
    congruenceTraceHom I b u g =
      Multiplicative.ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace)) := by
  rfl

/-- {name}`congruenceTraceHom` vanishes on the $`I^2`-congruence kernel of {lean}`GL n R`. -/
theorem congruenceTraceHom_eq_one_of_mem_ker_sq (I : Ideal R) (b : Matrix n n R)
    (u : R ⧸ I ^ 2 →+ M) (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker)
    (hg : g.val ∈ (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (I ^ 2))).ker) :
    congruenceTraceHom I b u g = 1 := by
  have hmem : (b * (g.val.val - 1)).trace ∈ I ^ 2 :=
    Ideal.sum_mem _ fun i _ ↦
      Matrix.mul_apply_mem_left ((mem_ker_map_quotientMk_iff (I ^ 2)).mp hg) b i i
  rw [congruenceTraceHom_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, ofAdd_zero]

end Matrix.GeneralLinearGroup

namespace ValuationSubring

/-- Given a valuation subring {lean}`O` of a field {lean}`K`, an integral matrix {lean}`b` whose
reduction to the residue field of {lean}`O` has irreducible characteristic polynomial, an element
$`a \in I` of an ideal {lean}`I` of {lean}`O`, and a nonzero singular matrix
{lean}`ε : Matrix n n K` (for instance any nontrivial idempotent $`\varepsilon \ne 0, 1`), there
exist $`g` in the {lean}`I`-congruence kernel of {lean}`GL n O` and $`Y` of type
{lean}`Matrix n n K` such that $`g = 1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` over {lean}`K`
and $`\operatorname{tr}(b (g - 1)) = a`.
-/
theorem exists_congruence_unipotent_trace_eq {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (O : ValuationSubring K) {I : Ideal O} {b : Matrix n n O}
    (hb : Irreducible (b.map (IsLocalRing.residue O)).charpoly) {a : O} (ha : a ∈ I)
    {ε : Matrix n n K} (hε₀ : ε ≠ 0) (hε : ¬ IsUnit ε) :
    ∃ (g : GL n O) (Y : Matrix n n K),
      g ∈ (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ∧
      (GeneralLinearGroup.map O.subtype g).val = 1 + ε * Y * (1 - ε) ∧
      (b * (g.val - 1)).trace = a := by
  obtain ⟨k, k', d, hε_eq⟩ := O.exists_eq_mul_diagonal_mul ε
  have hb' : Irreducible ((k⁻¹.val * b * k.val).map (IsLocalRing.residue O)).charpoly := by
    rwa [Matrix.charpoly_map, Matrix.coe_units_inv, Matrix.charpoly_units_conj' k,
      ← Matrix.charpoly_map]
  have hd_zero : ∃ j : n, d j = 0 := by
    by_contra! hd_ne
    exact hε (hε_eq ▸ ((GeneralLinearGroup.map O.subtype k).isUnit.mul
      (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ (hd_ne j).isUnit))).mul
      (GeneralLinearGroup.map O.subtype k').isUnit)
  have hd_ne : ∃ i : n, d i ≠ 0 := by
    by_contra! hd_all
    exact hε₀ (by simp [hε_eq, funext hd_all])
  obtain ⟨j, i, hj, hi, h_res_ne⟩ :=
    Matrix.exists_ne_zero_of_irreducible_charpoly hb' hd_zero hd_ne
  obtain ⟨u, hu⟩ : IsUnit ((k⁻¹.val * b * k.val) j i) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h_res_ne
  have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
  let c : O := u⁻¹.val * a
  let g : GL n O := k * TauCeti.transvectionUnit hne c * k⁻¹
  have hg_sub : g.val - 1 = k.val * Matrix.single i j c * k⁻¹.val := by
    simp [g, TauCeti.coe_transvectionUnit_eq_one_add_single, mul_add, add_mul, mul_assoc]
  obtain ⟨Y, hY⟩ := Matrix.exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul hε_eq hj hi (c : K)
  refine ⟨g, Y, ?_, ?_, ?_⟩
  · refine (MonoidHom.normal_ker _).conj_mem _ ?_ k
    rw [MonoidHom.mem_ker, TauCeti.map_transvectionUnit,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ ha), TauCeti.transvectionUnit_zero]
  · have h := congrArg (RingHom.mapMatrix O.subtype) hg_sub
    have hk_inv : k⁻¹.val.map O.subtype = (GeneralLinearGroup.map O.subtype k)⁻¹.val :=
      congrArg Units.val (map_inv (GeneralLinearGroup.map O.subtype) k)
    simp only [map_sub, map_one, map_mul, RingHom.mapMatrix_apply, Matrix.map_single, hk_inv] at h
    exact (eq_add_of_sub_eq' h).trans hY
  · have htr : (b * (g.val - 1)).trace = (k⁻¹.val * b * k.val) j i * c := by
      calc (b * (g.val - 1)).trace
          = ((b * k.val * Matrix.single i j c) * k⁻¹.val).trace := by rw [hg_sub]; simp [mul_assoc]
        _ = (k⁻¹.val * (b * k.val * Matrix.single i j c)).trace := Matrix.trace_mul_comm _ _
        _ = ((k⁻¹.val * b * k.val) * Matrix.single i j c).trace := by simp [mul_assoc]
        _ = (k⁻¹.val * b * k.val) j i * c := Matrix.trace_mul_single ..
    rw [htr, ← hu]
    simp [c]

/-- Over a valuation subring {lean}`O` of a field {lean}`K` with finite residue field, any
$`a \in I` and additive homomorphism {lean}`u : O ⧸ I ^ 2 →+ M` nontrivial at {lean}`a` yield, in
every positive dimension {lean}`N`, a group homomorphism on the {lean}`I`-congruence kernel of
{lean}`GL (Fin N) O` that vanishes on the $`I^2`-congruence kernel and is nontrivial on elements of
the form $`1 + \varepsilon \cdot Y \cdot (1 - \varepsilon)` for every nonzero singular matrix
$`\varepsilon` (and in particular on the unipotent radical
$`1 + \varepsilon M_N(K) (1 - \varepsilon)` associated to every nontrivial idempotent
$`\varepsilon \ne 0, 1`). -/
theorem exists_cuspidal_congruence_hom {K M : Type*} [Field K] [AddCommGroup M]
    (O : ValuationSubring K) [Finite (IsLocalRing.ResidueField O)] (I : Ideal O) {a : O}
    (ha : a ∈ I) (u : O ⧸ I ^ 2 →+ M) (hu : u (Ideal.Quotient.mk (I ^ 2) a) ≠ 0) (N : ℕ)
    [NeZero N] :
    ∃ θ : (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)).ker →* Multiplicative M,
      (∀ g, g.val ∈ (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk (I ^ 2))).ker →
        θ g = 1) ∧
      ∀ ε : Matrix (Fin N) (Fin N) K, ε ≠ 0 → ¬ IsUnit ε →
        ∃ (g : (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)).ker)
          (Y : Matrix (Fin N) (Fin N) K),
          (GeneralLinearGroup.map O.subtype g.val).val = 1 + ε * Y * (1 - ε) ∧ θ g ≠ 1 := by
  obtain ⟨b, hb⟩ := Matrix.exists_irreducible_charpoly_residue (R := O) N
  refine ⟨GeneralLinearGroup.congruenceTraceHom I b u,
    fun g hg ↦ GeneralLinearGroup.congruenceTraceHom_eq_one_of_mem_ker_sq I b u g hg,
    fun ε hε₀ hε ↦ ?_⟩
  obtain ⟨g, Y, hg, hY, htr⟩ := O.exists_congruence_unipotent_trace_eq hb ha hε₀ hε
  refine ⟨⟨g, hg⟩, Y, hY, ?_⟩
  simp [htr, hu]

end ValuationSubring
