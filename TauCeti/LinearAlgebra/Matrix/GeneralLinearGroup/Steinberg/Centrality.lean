/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.RowColumn
import scripts.DocRoles

set_option doc.verso true

/-!
# Centrality of $`\ker(\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R))`

For an associative unital ring $`R`, the canonical group homomorphism
{name}`TauCeti.SteinbergGroup.toStableGL` from $`\operatorname{St}(R)` to
$`\operatorname{GL}_{\infty}(R)` has image the stable elementary subgroup $`E_{\infty}(R)`.
Every element $`z \in \ker(\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R))` comes from
$`\operatorname{St}_n(R)` for some $`n`. Inside $`\operatorname{St}_{n + 1}(R)`, the stabilized
subgroup $`\operatorname{St}_n(R)` normalizes the $`n`-th column root subgroup
$`P_n = \langle x_{in}(a) | i < n\rangle`, the range of
{name}`TauCeti.IndexedSteinbergGroup.colHom`, on which
{name (full := TauCeti.IndexedSteinbergGroup.toGL)}`toGL` is injective
({name}`TauCeti.IndexedSteinbergGroup.toGL_comp_colHom_injective`). Hence $`z` centralizes $`P_n`,
and by opposite-ring inverse-transpose duality
({name (full := TauCeti.IndexedSteinbergGroup.transposeOp)}`IndexedSteinbergGroup.transposeOp`) it
also centralizes the $`n`-th row root subgroup $`\langle x_{nj}(b) | j < n\rangle`, and therefore
every generator $`x_{pq}(b) = [x_{pn}(b), x_{nq}(1)]` with $`p, q < n`.

## Main results

* {forward}`TauCeti.SteinbergGroup.ker_toStableGL_le_center`: $`\ker(\operatorname{toStableGL}(R))`
  lies in the center of $`\operatorname{St}(R)`.
* {forward}`TauCeti.SteinbergGroup.ker_toStableGL_eq_center`: $`\ker(\operatorname{toStableGL}(R))`
  is the center of $`\operatorname{St}(R)`.

## References

* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §5,
  Theorem 5.1.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §5, Theorem 5.2.1.
-/

public section

noncomputable section

open Matrix Subgroup

open scoped commutatorElement

namespace TauCeti

universe u

/-! ## Centrality of $`\ker(\operatorname{toStableGL}(R))` -/

namespace SteinbergGroup

section Center

variable {R : Type u} [Ring R]

/-- Stabilization $`\operatorname{St}_n(R) \to \operatorname{St}_{n + 1}(R)` lands in the normalizer
of the column root subgroup at the new last index, since every generator $`x_{ij}(c)` with
$`i, j < n` normalizes it ({name}`TauCeti.IndexedSteinbergGroup.x_mem_normalizer_range_colHom`). -/
private theorem range_stabilize_le_normalizer_colHom (n : ℕ) :
    (stabilize (Nat.le_succ n) (R := R)).range ≤
      Subgroup.normalizer ((IndexedSteinbergGroup.colHom (R := R) (Fin.last n)).range :
        Set (IndexedSteinbergGroup (Fin (n + 1)) R)) := by
  have hcastEmb : Fin.castLEEmb (Nat.le_succ n) = Fin.castSuccEmb := by
    ext p
    simp
  rw [IndexedSteinbergGroup.range_le_iff]
  intro i j hij c
  simp only [stabilize, hcastEmb, IndexedSteinbergGroup.mapIndex_x, Fin.castSuccEmb_apply]
  exact IndexedSteinbergGroup.x_mem_normalizer_range_colHom _ (Fin.castSucc_lt_last i).ne
    (Fin.castSucc_lt_last j).ne c

/-- Any element of $`\operatorname{St}_n(R)` in the kernel of
{name (full := TauCeti.IndexedSteinbergGroup.toGL)}`toGL` commutes, after stabilizing to
$`\operatorname{St}_{n + 1}(R)`, with every column generator $`x_{p, n}(b)` ($`p < n`). -/
private theorem commute_stabilize_col {n : ℕ} {u : IndexedSteinbergGroup (Fin n) R}
    (hu : IndexedSteinbergGroup.toGL u = 1) (p : Fin n) (b : R) :
    Commute (stabilize (Nat.le_succ n) u)
      (IndexedSteinbergGroup.x (Fin.castSucc_lt_last p).ne b) := by
  have hinf : (IndexedSteinbergGroup.toGL (ι := Fin (n + 1)) (R := R)).ker ⊓
      (IndexedSteinbergGroup.colHom (R := R) (Fin.last n)).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hker, ⟨v, rfl⟩⟩
    have hv : v = 1 := IndexedSteinbergGroup.toGL_comp_colHom_injective (Fin.last n)
      (by simpa using hker)
    rw [hv, map_one, Subgroup.mem_bot]
  have hle := inf_normalizer_le_centralizer_of_inf_eq_bot Subgroup.le_normalizer_of_normal hinf
  have hker_u : stabilize (Nat.le_succ n) u ∈
      (IndexedSteinbergGroup.toGL (ι := Fin (n + 1)) (R := R)).ker := by
    rw [MonoidHom.mem_ker, IndexedSteinbergGroup.toGL_mapIndex_castLE, hu, map_one]
  have hmem : stabilize (Nat.le_succ n) u ∈
      Subgroup.centralizer ((IndexedSteinbergGroup.colHom (R := R) (Fin.last n)).range :
        Set (IndexedSteinbergGroup (Fin (n + 1)) R)) :=
    hle ⟨hker_u, range_stabilize_le_normalizer_colHom n ⟨u, rfl⟩⟩
  exact (Subgroup.mem_centralizer_iff.mp hmem _
    (IndexedSteinbergGroup.x_mem_range_colHom ⟨p.castSucc, (Fin.castSucc_lt_last p).ne⟩ b)).symm

/-- Any element of $`\operatorname{St}_n(R)` in the kernel of
{name (full := TauCeti.IndexedSteinbergGroup.toGL)}`toGL` commutes, after stabilizing to
$`\operatorname{St}_{n + 1}(R)`, with every row generator $`x_{n, q}(b)` ($`q < n`). -/
private theorem commute_stabilize_row {n : ℕ} {u : IndexedSteinbergGroup (Fin n) R}
    (hu : IndexedSteinbergGroup.toGL u = 1) (q : Fin n) (b : R) :
    Commute (stabilize (Nat.le_succ n) u)
      (IndexedSteinbergGroup.x (Fin.castSucc_lt_last q).ne.symm b) := by
  have hu_op : IndexedSteinbergGroup.toGL (IndexedSteinbergGroup.transposeOp u) = 1 := by
    apply Units.ext
    simp [IndexedSteinbergGroup.coe_toGL_transposeOp, hu]
  have h := (commute_stabilize_col hu_op q (MulOpposite.op (-b))).map
    (IndexedSteinbergGroup.transposeOp (ι := Fin (n + 1)) (R := R)).symm
  rwa [← IndexedSteinbergGroup.transposeOp_mapIndex, MulEquiv.symm_apply_apply,
    IndexedSteinbergGroup.transposeOp_symm_x, MulOpposite.unop_op, neg_neg] at h

/-- *Milnor's centrality theorem ($`K_2(R) \le Z(\operatorname{St}(R))`).* The kernel of
{lean}`toStableGL R` lies in the center of {lean}`SteinbergGroup R`. -/
theorem ker_toStableGL_le_center :
    (toStableGL R).ker ≤ Subgroup.center (SteinbergGroup R) := by
  intro z hz
  obtain ⟨m, u, rfl⟩ := exists_ofFin z
  refine IndexedSteinbergGroup.mem_center_iff_forall_commute_x.2 fun p q hpq b ↦ ?_
  let n := max m (max p q + 1)
  have hmn : m ≤ n := le_max_left _ _
  have hp : p < n := by omega
  have hq : q < n := by omega
  let u' : IndexedSteinbergGroup (Fin n) R := stabilize hmn u
  have hu' : IndexedSteinbergGroup.toGL u' = 1 := by
    apply StableGeneralLinearGroup.of_injective n
    rw [← toStableGL_ofFin, ofFin_stabilize, map_one]
    exact hz
  have hcp := commute_stabilize_col hu' ⟨p, hp⟩ b
  have hcq := commute_stabilize_row hu' ⟨q, hq⟩ (1 : R)
  have hcomm_fin : Commute (stabilize (Nat.le_succ n) u')
      ⁅IndexedSteinbergGroup.x (Fin.castSucc_lt_last ⟨p, hp⟩).ne b,
        IndexedSteinbergGroup.x (Fin.castSucc_lt_last ⟨q, hq⟩).ne.symm (1 : R)⁆ := by
    rw [commutatorElement_def]
    exact ((hcp.mul_right hcq).mul_right hcp.inv_right).mul_right hcq.inv_right
  have hpq_fin : (⟨p, hp⟩ : Fin n).castSucc ≠ (⟨q, hq⟩ : Fin n).castSucc := fun h ↦
    hpq (congrArg Fin.val h)
  rw [IndexedSteinbergGroup.commutatorElement_x _ _ hpq_fin, mul_one] at hcomm_fin
  have hcomm := hcomm_fin.map (ofFin R (n + 1))
  rw [ofFin_stabilize, ofFin_stabilize, ofFin_x] at hcomm
  simpa only [Fin.val_castSucc] using hcomm

variable (R) in
/-- *$`\ker(\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R))` is the center of the Steinberg
group $`\operatorname{St}(R)`.* The kernel is central by
{name}`TauCeti.SteinbergGroup.ker_toStableGL_le_center`; conversely a central element of
$`\operatorname{St}(R)` maps to an element of $`\operatorname{GL}_{\infty}(R)` commuting with the
image $`E_{\infty}(R)`, whose centralizer is trivial. -/
theorem ker_toStableGL_eq_center :
    (toStableGL R).ker = Subgroup.center (SteinbergGroup R) := by
  refine le_antisymm ker_toStableGL_le_center fun z hz ↦ ?_
  rw [MonoidHom.mem_ker, ← Subgroup.mem_bot,
    ← StableGeneralLinearGroup.centralizer_elementarySubgroup, ← range_toStableGL,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨w, rfl⟩
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz w]

end Center

end SteinbergGroup

end TauCeti
