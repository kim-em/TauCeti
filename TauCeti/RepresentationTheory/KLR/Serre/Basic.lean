/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RingTheory.Idempotents.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre decomposition for $`a_{ij} = -1`

Let $`i \ne j` be colours with Cartan entry $`a_{ij} = -1`, so that the Serre relation between them
involves $`m = 1 - a_{ij} = 2` copies of $`i`. On three strands, with $`R = R_3` the finite-colour
quiver Hecke algebra, put

* $`E_0 = e(j i^{(2)}) = -y_2 \psi_2 e(jii)`,
* $`E_1 = e(iji)`,
* $`E_2 = e(i^{(2)} j) = -y_1 \psi_1 e(iij)`,

where $`-y_r \psi_r` on two strands of colour $`i` is the divided-power idempotent $`e(i^{(2)})`.
These are idempotents ({forward}`TauCeti.KLR.QuiverHeckeAlgebra.isIdempotentElem_serreIdempotent`).
Right multiplication by the elements

* $`d_0 = E_0 \psi_1 E_1` and $`d_1 = E_1 \psi_2 \psi_1 E_2` (the differentials),
* $`\eta_0 = E_1 \psi_1 \psi_2 E_0` and $`\eta_1 = E_2 \psi_2 E_1` (the homotopies, up to the
  scalars below)

gives maps of left ideals $`RE_0 \to RE_1 \to RE_2` and back. With $`t = t_{ij}` the leading unit of
$`Q_{ij}(u, v) = t(u) + (\operatorname{terms}(in, v))`, they satisfy

* $`d_0 d_1 = 0` and $`\eta_1 \eta_0 = 0`;
* $`d_0 \eta_0 = -t E_0`, $`\eta_1 d_1 = t E_2` and $`d_1 \eta_1 = t E_1 + \eta_0 d_0`.

So $`d` is a split complex, with contracting homotopy $`-t^{-1} \eta_0`, $`t^{-1} \eta_1`, and
{forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv` is the resulting isomorphism of left modules
$`RE_0 \oplus RE_2 \cong RE_1`, that is $`P(j i^{(2)}) \oplus P(i^{(2)} j) \cong P(iji)`. It is the
module-theoretic counterpart of the divided-power Serre relation
$`\theta_i^{(2)} \theta_j - \theta_i \theta_j \theta_i + \theta_j \theta_i^{(2)} = 0`; gradings are
not treated here. Everything holds over every commutative ring, for every finite colour set and all
parameters, whatever the entry $`a_{ji}`: the computation only uses that $`u` occurs in
$`Q_{ij}(u, v)` through the term $`t u`, and $`v` in $`Q_{ji}(u, v)` through $`t v`.

The two products that vanish hold without the hypothesis $`a_{ij} = -1`. The elements $`d_k`,
$`\eta_k` are the images, under the anti-involution fixing the generators, of the maps in Rouquier's
Lemma 3.13.

## Main definitions

* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreIdempotent`: the idempotents $`E_0`, $`E_1`, $`E_2`.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential`: the elements $`d_0`, $`d_1`.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreHomotopy`: the elements $`\eta_0`, $`\eta_1`.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreNormalizedHomotopy`: the contracting homotopy
  $`(-t^{-1}\eta_0, t^{-1}\eta_1)`.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`: the isomorphism
  $`RE_0 \times RE_2 \simeq RE_1` of left $`R`-modules.

## Main results

* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreSplitting`: the nine split-complex identities for
  the differentials and normalized homotopies, shared by the projective-module and induction Serre
  decompositions.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential_zero_mul_serreDifferential_one`:
  $`d_0 d_1 = 0`.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential_zero_mul_serreHomotopy_zero`,
  {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreHomotopy_one_mul_serreDifferential_one` and
  {forward}`TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential_one_mul_serreHomotopy_one`: the
  homotopy identities $`d_0 \eta_0 = -t E_0`, $`\eta_1 d_1 = t E_2` and
  $`d_1 \eta_1 = t E_1 + \eta_0 d_0`.

## References

* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  Proposition 2.13 (simply laced).
* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups II_,
  Proposition 6.
* R. Rouquier, _2-Kac–Moody algebras_, Lemma 3.13.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-! ### Moving idempotents and local relations on three strands -/

section Local

variable (i j : I)

/-- Moving a sequence idempotent past $`\psi_2` exchanges its last two colours. -/
private theorem e_mul_psi_one_mul (a b c : I) (x : QuiverHeckeAlgebra P 3) :
    e ![a, b, c] * (psi 1 * x) = psi 1 * (e ![a, c, b] * x) := by
  rw [← mul_assoc, e_mul_psi, mul_assoc]
  congr 3
  funext t
  fin_cases t <;> simp [Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]

/-- Moving a sequence idempotent past $`\psi_1` exchanges its first two colours. -/
private theorem e_mul_psi_zero_mul (a b c : I) (x : QuiverHeckeAlgebra P 3) :
    e ![a, b, c] * (psi 0 * x) = psi 0 * (e ![b, a, c] * x) := by
  rw [← mul_assoc, e_mul_psi, mul_assoc]
  congr 3
  funext t
  fin_cases t <;> simp [Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]

private theorem e_mul_y_mul (l : Fin 3 → I) (r : Fin 3) (x : QuiverHeckeAlgebra P 3) :
    e l * (y r * x) = y r * (e l * x) := by
  rw [← mul_assoc, ← (commute_y_e r l).eq, mul_assoc]

private theorem psi_zero_mul_e_iij :
    psi (P := P) (n := 3) 0 * e ![i, i, j] = e ![i, i, j] * psi 0 :=
  (commute_psi_e_of_eq 0 rfl).eq

private theorem psi_one_mul_e_jii :
    psi (P := P) (n := 3) 1 * e ![j, i, i] = e ![j, i, i] * psi 1 :=
  (commute_psi_e_of_eq 1 rfl).eq

/-- $`\psi_1 y_1 \psi_1 e(iij) = -\psi_1 e(iij)`. -/
private theorem psi_y_psi_iij :
    psi (P := P) (n := 3) 0 * (y 0 * (psi 0 * e ![i, i, j])) = -(psi 0 * e ![i, i, j]) := by
  simpa [mul_assoc] using psi_mul_y_mul_psi_mul_e_of_eq (P := P) (n := 3) 0 (i := ![i, i, j]) rfl

/-- $`\psi_1 y_2 \psi_1 e(iij) = \psi_1 e(iij)`. -/
private theorem psi_y_succ_psi_iij :
    psi (P := P) (n := 3) 0 * (y 1 * (psi 0 * e ![i, i, j])) = psi 0 * e ![i, i, j] := by
  simpa [mul_assoc] using
    psi_mul_y_succ_mul_psi_mul_e_of_eq (P := P) (n := 3) 0 (i := ![i, i, j]) rfl

/-- $`\psi_2 y_2 \psi_2 e(jii) = -\psi_2 e(jii)`. -/
private theorem psi_y_psi_jii :
    psi (P := P) (n := 3) 1 * (y 1 * (psi 1 * e ![j, i, i])) = -(psi 1 * e ![j, i, i]) := by
  simpa [mul_assoc] using psi_mul_y_mul_psi_mul_e_of_eq (P := P) (n := 3) 1 (i := ![j, i, i]) rfl

private theorem psi_psi_iij : psi (P := P) (n := 3) 0 * (psi 0 * e ![i, i, j]) = 0 := by
  simpa [mul_assoc] using psi_mul_self_mul_e_of_eq (P := P) (n := 3) 0 (i := ![i, i, j]) rfl

private theorem psi_psi_jii : psi (P := P) (n := 3) 1 * (psi 1 * e ![j, i, i]) = 0 := by
  simpa [mul_assoc] using psi_mul_self_mul_e_of_eq (P := P) (n := 3) 1 (i := ![j, i, i]) rfl

/-- $`\psi_1 y_1 \psi_1 \psi_2 e(iji) = -\psi_1 \psi_2 e(iji)`. -/
private theorem psi_y_psi_psi_iji :
    psi (P := P) (n := 3) 0 * (y 0 * (psi 0 * (psi 1 * e ![i, j, i]))) =
      -(psi 0 * (psi 1 * e ![i, j, i])) := by
  have h : psi (P := P) (n := 3) 1 * e ![i, j, i] = e ![i, i, j] * psi 1 := by
    simpa using (e_mul_psi_one_mul (P := P) i i j 1).symm
  calc psi (P := P) (n := 3) 0 * (y 0 * (psi 0 * (psi 1 * e ![i, j, i])))
      = psi 0 * (y 0 * (psi 0 * e ![i, i, j])) * psi 1 := by
        rw [h]
        simp only [mul_assoc]
    _ = _ := by
        rw [psi_y_psi_iij, h]
        simp [mul_assoc]

/-- $`\psi_2 y_2 \psi_2 \psi_1 e(iji) = -\psi_2 \psi_1 e(iji)`. -/
private theorem psi_y_psi_psi_iji' :
    psi (P := P) (n := 3) 1 * (y 1 * (psi 1 * (psi 0 * e ![i, j, i]))) =
      -(psi 1 * (psi 0 * e ![i, j, i])) := by
  have h : psi (P := P) (n := 3) 0 * e ![i, j, i] = e ![j, i, i] * psi 0 := by
    simpa using (e_mul_psi_zero_mul (P := P) j i i 1).symm
  calc psi (P := P) (n := 3) 1 * (y 1 * (psi 1 * (psi 0 * e ![i, j, i])))
      = psi 1 * (y 1 * (psi 1 * e ![j, i, i])) * psi 0 := by
        rw [h]
        simp only [mul_assoc]
    _ = _ := by
        rw [psi_y_psi_jii, h]
        simp [mul_assoc]

/-- The braid relation on $`iij`, whose outer colours differ, kills
$`\psi_2 \psi_1 \psi_2 \psi_1 e(iij)`. -/
private theorem psi_psi_psi_psi_iij :
    psi (P := P) (n := 3) 1 * (psi 0 * (psi 1 * (psi 0 * e ![i, i, j]))) = 0 := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![i, i, j]
  have hb' : psi (P := P) (n := 3) 1 * psi 0 * psi 1 * e ![i, i, j] =
      psi 0 * psi 1 * psi 0 * e ![i, i, j] := by
    rw [← sub_eq_zero, ← sub_mul, hb]
    split_ifs <;> simp
  rw [psi_zero_mul_e_iij]
  simp only [← mul_assoc]
  rw [hb', mul_assoc _ (e _), ← psi_zero_mul_e_iij]
  simp [mul_assoc, psi_psi_iij]

/-- The braid relation on $`jii`, whose outer colours differ, kills
$`\psi_1 \psi_2 \psi_1 \psi_2 e(jii)`. -/
private theorem psi_psi_psi_psi_jii :
    psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * (psi 1 * e ![j, i, i]))) = 0 := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![j, i, i]
  have hb' : psi (P := P) (n := 3) 0 * psi 1 * psi 0 * e ![j, i, i] =
      psi 1 * psi 0 * psi 1 * e ![j, i, i] := by
    rw [eq_comm, ← sub_eq_zero, ← sub_mul, hb]
    split_ifs with h
    · obtain rfl : j = i := by simpa using h
      simp
    · rfl
  rw [psi_one_mul_e_jii]
  simp only [← mul_assoc]
  rw [hb', mul_assoc _ (e _), ← psi_one_mul_e_jii]
  simp [mul_assoc, psi_psi_jii]

variable {i j}

/-- On $`iji` the braid defect is the leading unit $`t_{ij}`, when $`a_{ij} = -1`. -/
private theorem braid_iji (ha : A.cartan i j = -1) :
    psi (P := P) (n := 3) 1 * (psi 0 * (psi 1 * e ![i, j, i])) -
        psi 0 * (psi 1 * (psi 0 * e ![i, j, i])) =
      (P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • e ![i, j, i] := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![i, j, i]
  simp only [← mul_assoc, ← sub_mul]
  rw [hb]
  simp [ha, Algebra.smul_def]

/-- $`\psi_2 \psi_1^2 \psi_2 e(jii) = -t_{ij} \psi_2 e(jii)`, when $`a_{ij} = -1`. -/
private theorem psi_psi_psi_psi_jii_of_cartan (ha : A.cartan i j = -1) :
    psi (P := P) (n := 3) 1 * (psi 0 * (psi 0 * (psi 1 * e ![j, i, i]))) =
      -((P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • (psi 1 * e ![j, i, i])) := by
  have hq : psi (P := P) (n := 3) 0 * psi 0 * e ![j, i, i] =
      orderedProdEval ![y 0, y 1] (P.Q j i) * e ![j, i, i] := by
    simpa using psi_mul_self_mul_e (P := P) (n := 3) 0 ![j, i, i]
  -- `Q_ji(y₁, y₂)` is `t_ij y₂` plus a polynomial in `y₁`, which commutes with `ψ₂`.
  have hU : Commute (psi (P := P) (n := 3) 1) (orderedProdEval ![y 0, 0] (P.Q j i)) :=
    commute_orderedProdEval (fun t => by
      fin_cases t
      · exact commute_psi_y 1 0 (by decide) (by decide)
      · exact Commute.zero_right _) _
  calc psi (P := P) (n := 3) 1 * (psi 0 * (psi 0 * (psi 1 * e ![j, i, i])))
      = psi 1 * ((psi 0 * psi 0 * e ![j, i, i]) * psi 1) := by
        rw [psi_one_mul_e_jii]
        simp only [mul_assoc]
    _ = psi 1 * (orderedProdEval ![y 0, y 1] (P.Q j i) * (psi 1 * e ![j, i, i])) := by
        rw [hq, mul_assoc, ← psi_one_mul_e_jii]
    _ = orderedProdEval ![y 0, 0] (P.Q j i) * (psi 1 * (psi 1 * e ![j, i, i])) +
          (P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) •
            (psi 1 * (y 1 * (psi 1 * e ![j, i, i]))) := by
        rw [P.orderedProdEval_Q_eq_add_smul_of_cartan_eq_neg_one ha, add_mul, mul_add,
          ← mul_assoc, hU.eq, mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [psi_psi_jii, psi_y_psi_jii, mul_zero, zero_add, smul_neg]

/-- $`\psi_1 \psi_2^2 \psi_1 e(iij) = t_{ij} \psi_1 e(iij)`, when $`a_{ij} = -1`. -/
private theorem psi_psi_psi_psi_iij_of_cartan (ha : A.cartan i j = -1) :
    psi (P := P) (n := 3) 0 * (psi 1 * (psi 1 * (psi 0 * e ![i, i, j]))) =
      (P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • (psi 0 * e ![i, i, j]) := by
  have hq : psi (P := P) (n := 3) 1 * psi 1 * e ![i, i, j] =
      orderedProdEval ![y 1, y 2] (P.Q i j) * e ![i, i, j] := by
    simpa using psi_mul_self_mul_e (P := P) (n := 3) 1 ![i, i, j]
  -- `Q_ij(y₂, y₃)` is `t_ij y₂` plus a polynomial in `y₃`, which commutes with `ψ₁`.
  have hV : Commute (psi (P := P) (n := 3) 0) (orderedProdEval ![0, y 2] (P.Q i j)) :=
    commute_orderedProdEval (fun t => by
      fin_cases t
      · exact Commute.zero_right _
      · exact commute_psi_y 0 2 (by decide) (by decide)) _
  calc psi (P := P) (n := 3) 0 * (psi 1 * (psi 1 * (psi 0 * e ![i, i, j])))
      = psi 0 * ((psi 1 * psi 1 * e ![i, i, j]) * psi 0) := by
        rw [psi_zero_mul_e_iij]
        simp only [mul_assoc]
    _ = psi 0 * (orderedProdEval ![y 1, y 2] (P.Q i j) * (psi 0 * e ![i, i, j])) := by
        rw [hq, mul_assoc, ← psi_zero_mul_e_iij]
    _ = (P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • (psi 0 * (y 1 * (psi 0 * e ![i, i, j]))) +
          orderedProdEval ![0, y 2] (P.Q i j) * (psi 0 * (psi 0 * e ![i, i, j])) := by
        rw [P.orderedProdEval_Q_eq_smul_add_of_cartan_eq_neg_one ha, add_mul, mul_add,
          ← mul_assoc (psi 0) (orderedProdEval _ _), hV.eq, mul_assoc, smul_mul_assoc,
          mul_smul_comm]
    _ = _ := by rw [psi_psi_iij, psi_y_succ_psi_iij, mul_zero, add_zero]

end Local

/-! ### The Serre idempotents, differentials and homotopies -/

section Defs

variable (P) (i j : I)

/-- The idempotents $`E_0 = e(j i^{(2)}) = -y_2 \psi_2 e(jii)`, $`E_1 = e(iji)` and
$`E_2 = e(i^{(2)} j) = -y_1 \psi_1 e(iij)` of the Serre decomposition, on three strands. -/
def serreIdempotent : Fin 3 → QuiverHeckeAlgebra P 3 :=
  ![-(y 1 * psi 1 * e ![j, i, i]), e ![i, j, i], -(y 0 * psi 0 * e ![i, i, j])]

/-- The Serre differentials $`d_0 = E_0 \psi_1 E_1` and $`d_1 = E_1 \psi_2 \psi_1 E_2`. Right
multiplication by $`d_k` maps the left ideal generated by $`E_k` to the one generated by $`E_{k+1}`.
-/
def serreDifferential : Fin 2 → QuiverHeckeAlgebra P 3 :=
  ![serreIdempotent P i j 0 * psi 0 * serreIdempotent P i j 1,
    serreIdempotent P i j 1 * psi 1 * psi 0 * serreIdempotent P i j 2]

/-- The Serre homotopies $`\eta_0 = E_1 \psi_1 \psi_2 E_0` and $`\eta_1 = E_2 \psi_2 E_1`. Right
multiplication by $`\eta_k` maps the left ideal generated by $`E_{k+1}` to the one generated by
$`E_k`. After scaling by $`-t_{ij}^{-1}` and $`t_{ij}^{-1}` they contract the complex given by the
differentials. -/
def serreHomotopy : Fin 2 → QuiverHeckeAlgebra P 3 :=
  ![serreIdempotent P i j 1 * psi 0 * psi 1 * serreIdempotent P i j 0,
    serreIdempotent P i j 2 * psi 1 * serreIdempotent P i j 1]

/-- The Serre differentials as products of idempotents and crossings. -/
theorem serreDifferential_def : serreDifferential P i j =
    ![serreIdempotent P i j 0 * psi 0 * serreIdempotent P i j 1,
      serreIdempotent P i j 1 * psi 1 * psi 0 * serreIdempotent P i j 2] := (rfl)

/-- The Serre homotopies as products of idempotents and crossings. -/
theorem serreHomotopy_def : serreHomotopy P i j =
    ![serreIdempotent P i j 1 * psi 0 * psi 1 * serreIdempotent P i j 0,
      serreIdempotent P i j 2 * psi 1 * serreIdempotent P i j 1] := (rfl)

@[simp]
theorem serreIdempotent_zero : serreIdempotent P i j 0 = -(y 1 * psi 1 * e ![j, i, i]) := (rfl)

@[simp]
theorem serreIdempotent_one : serreIdempotent P i j 1 = e ![i, j, i] := (rfl)

@[simp]
theorem serreIdempotent_two : serreIdempotent P i j 2 = -(y 0 * psi 0 * e ![i, i, j]) := (rfl)

end Defs

variable (i j : I)

/-- The Serre elements $`E_0`, $`E_1`, $`E_2` are idempotent. -/
theorem isIdempotentElem_serreIdempotent (r : Fin 3) :
    IsIdempotentElem (serreIdempotent P i j r) := by
  fin_cases r
  · simp [IsIdempotentElem, mul_assoc, e_mul_psi_one_mul, e_mul_y_mul, psi_y_psi_jii]
  · exact isIdempotentElem_e P 3 _
  · simp [IsIdempotentElem, mul_assoc, e_mul_psi_zero_mul, e_mul_y_mul, psi_y_psi_iij]

/-- $`d_0 = -y_2 \psi_2 \psi_1 e(iji)`. -/
theorem serreDifferential_zero :
    serreDifferential P i j 0 = -(y 1 * psi 1 * psi 0 * e ![i, j, i]) := by
  simp [serreDifferential, mul_assoc, e_mul_psi_zero_mul]

/-- $`d_1 = \psi_2 \psi_1 e(iij)`. -/
theorem serreDifferential_one : serreDifferential P i j 1 = psi 1 * psi 0 * e ![i, i, j] := by
  simp [serreDifferential, mul_assoc, e_mul_psi_zero_mul, e_mul_psi_one_mul, psi_y_psi_iij]

/-- $`\eta_0 = \psi_1 \psi_2 e(jii)`. -/
theorem serreHomotopy_zero : serreHomotopy P i j 0 = psi 0 * psi 1 * e ![j, i, i] := by
  simp [serreHomotopy, mul_assoc, e_mul_psi_zero_mul, e_mul_psi_one_mul, psi_y_psi_jii]

/-- $`\eta_1 = -y_1 \psi_1 \psi_2 e(iji)`. -/
theorem serreHomotopy_one :
    serreHomotopy P i j 1 = -(y 0 * psi 0 * psi 1 * e ![i, j, i]) := by
  simp [serreHomotopy, mul_assoc, e_mul_psi_zero_mul, e_mul_psi_one_mul, e_mul_y_mul]

/-- The Serre differentials form a complex: $`d_0 d_1 = 0`. -/
theorem serreDifferential_zero_mul_serreDifferential_one :
    serreDifferential P i j 0 * serreDifferential P i j 1 = 0 := by
  simp [serreDifferential_zero, serreDifferential_one, mul_assoc, e_mul_psi_zero_mul,
    e_mul_psi_one_mul, psi_psi_psi_psi_iij]

/-- The Serre homotopies compose to zero: $`\eta_1 \eta_0 = 0`. -/
theorem serreHomotopy_one_mul_serreHomotopy_zero :
    serreHomotopy P i j 1 * serreHomotopy P i j 0 = 0 := by
  simp [serreHomotopy_zero, serreHomotopy_one, mul_assoc, e_mul_psi_zero_mul,
    e_mul_psi_one_mul, psi_psi_psi_psi_jii]

variable {i j}

/-- $`d_0 \eta_0 = -t_{ij} E_0` when $`a_{ij} = -1`. -/
theorem serreDifferential_zero_mul_serreHomotopy_zero (ha : A.cartan i j = -1) :
    serreDifferential P i j 0 * serreHomotopy P i j 0 =
      -((P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • serreIdempotent P i j 0) := by
  simp [serreDifferential_zero, serreHomotopy_zero, mul_assoc, e_mul_psi_zero_mul,
    e_mul_psi_one_mul, psi_psi_psi_psi_jii_of_cartan ha]

/-- $`\eta_1 d_1 = t_{ij} E_2` when $`a_{ij} = -1`. -/
theorem serreHomotopy_one_mul_serreDifferential_one (ha : A.cartan i j = -1) :
    serreHomotopy P i j 1 * serreDifferential P i j 1 =
      (P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • serreIdempotent P i j 2 := by
  simp [serreDifferential_one, serreHomotopy_one, mul_assoc, e_mul_psi_zero_mul,
    e_mul_psi_one_mul, psi_psi_psi_psi_iij_of_cartan ha]

/-- $`d_1 \eta_1 = t_{ij} E_1 + \eta_0 d_0` when $`a_{ij} = -1`: on $`e(iji)` this is the braid
relation $`\psi_2 \psi_1 \psi_2 e(iji) = (\psi_1 \psi_2 \psi_1 + t_{ij}) e(iji)`. -/
theorem serreDifferential_one_mul_serreHomotopy_one (ha : A.cartan i j = -1) :
    serreDifferential P i j 1 * serreHomotopy P i j 1 =
      (P.t i j (A.ne_of_cartan_eq_neg_one ha) : k) • serreIdempotent P i j 1 +
        serreHomotopy P i j 0 * serreDifferential P i j 0 := by
  rw [← sub_eq_iff_eq_add]
  simp [serreDifferential_zero, serreDifferential_one, serreHomotopy_zero, serreHomotopy_one,
    mul_assoc, e_mul_psi_zero_mul, e_mul_psi_one_mul, e_mul_y_mul, psi_y_psi_psi_iji,
    psi_y_psi_psi_iji', braid_iji ha]

/-! ### The Serre decomposition -/

section Equiv

variable (i j) in
/-- $`E_0 d_0 = d_0`. -/
theorem serreIdempotent_zero_mul_serreDifferential_zero :
    serreIdempotent P i j 0 * serreDifferential P i j 0 = serreDifferential P i j 0 := by
  simp only [serreDifferential, Matrix.cons_val_zero, ← mul_assoc,
    (isIdempotentElem_serreIdempotent i j 0).eq]

variable (i j) in
/-- $`d_0 E_1 = d_0`, so right multiplication by $`d_0` maps $`RE_0` to $`RE_1`. -/
theorem serreDifferential_zero_mul_serreIdempotent_one :
    serreDifferential P i j 0 * serreIdempotent P i j 1 = serreDifferential P i j 0 := by
  simp only [serreDifferential, Matrix.cons_val_zero, mul_assoc,
    (isIdempotentElem_serreIdempotent i j 1).eq]

variable (i j) in
/-- $`E_1 d_1 = d_1`. -/
theorem serreIdempotent_one_mul_serreDifferential_one :
    serreIdempotent P i j 1 * serreDifferential P i j 1 = serreDifferential P i j 1 := by
  simp only [serreDifferential, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← mul_assoc,
    (isIdempotentElem_serreIdempotent i j 1).eq]

variable (i j) in
/-- $`d_1 E_2 = d_1`, so right multiplication by $`d_1` maps $`RE_1` to $`RE_2`. -/
theorem serreDifferential_one_mul_serreIdempotent_two :
    serreDifferential P i j 1 * serreIdempotent P i j 2 = serreDifferential P i j 1 := by
  simp only [serreDifferential, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc,
    (isIdempotentElem_serreIdempotent i j 2).eq]

variable (i j) in
/-- $`E_1 \eta_0 = \eta_0`. -/
theorem serreIdempotent_one_mul_serreHomotopy_zero :
    serreIdempotent P i j 1 * serreHomotopy P i j 0 = serreHomotopy P i j 0 := by
  simp only [serreHomotopy, Matrix.cons_val_zero, ← mul_assoc,
    (isIdempotentElem_serreIdempotent i j 1).eq]

variable (i j) in
/-- $`\eta_0 E_0 = \eta_0`, so right multiplication by $`\eta_0` maps $`RE_1` to $`RE_0`. -/
theorem serreHomotopy_zero_mul_serreIdempotent_zero :
    serreHomotopy P i j 0 * serreIdempotent P i j 0 = serreHomotopy P i j 0 := by
  simp only [serreHomotopy, Matrix.cons_val_zero, mul_assoc,
    (isIdempotentElem_serreIdempotent i j 0).eq]

variable (i j) in
/-- $`E_2 \eta_1 = \eta_1`. -/
theorem serreIdempotent_two_mul_serreHomotopy_one :
    serreIdempotent P i j 2 * serreHomotopy P i j 1 = serreHomotopy P i j 1 := by
  simp only [serreHomotopy, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← mul_assoc,
    (isIdempotentElem_serreIdempotent i j 2).eq]

variable (i j) in
/-- $`\eta_1 E_1 = \eta_1`, so right multiplication by $`\eta_1` maps $`RE_2` to $`RE_1`. -/
theorem serreHomotopy_one_mul_serreIdempotent_one :
    serreHomotopy P i j 1 * serreIdempotent P i j 1 = serreHomotopy P i j 1 := by
  simp only [serreHomotopy, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc,
    (isIdempotentElem_serreIdempotent i j 1).eq]

/-- The normalized contracting homotopy of the Serre complex:
$`(-t_{ij}^{-1} \eta_0, t_{ij}^{-1} \eta_1)`. Its splitting identities are collected in
{forward}`serreSplitting`. -/
def serreNormalizedHomotopy (ha : A.cartan i j = -1) : Fin 2 → QuiverHeckeAlgebra P 3 :=
  ![-((↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) • serreHomotopy P i j 0),
    (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) • serreHomotopy P i j 1]

/-- The first normalized homotopy is the negative inverse-parameter multiple of η₀. -/
@[simp]
theorem serreNormalizedHomotopy_zero (ha : A.cartan i j = -1) :
    serreNormalizedHomotopy (P := P) ha 0 =
      -((↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) • serreHomotopy P i j 0) := by
  simp [serreNormalizedHomotopy]

/-- The second normalized homotopy is the inverse-parameter multiple of η₁. -/
@[simp]
theorem serreNormalizedHomotopy_one (ha : A.cartan i j = -1) :
    serreNormalizedHomotopy (P := P) ha 1 =
      (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) • serreHomotopy P i j 1 := by
  simp [serreNormalizedHomotopy]

/-- The normalized Serre complex satisfies the nine identities of a split complex of
principal left ideals. These witnesses are shared by the projective-module and induction
Serre decompositions. -/
theorem serreSplitting (ha : A.cartan i j = -1) :
    serreDifferential P i j 0 * serreIdempotent P i j 1 = serreDifferential P i j 0 ∧
    serreNormalizedHomotopy (P := P) ha 0 * serreIdempotent P i j 0 =
      serreNormalizedHomotopy (P := P) ha 0 ∧
    serreDifferential P i j 1 * serreIdempotent P i j 2 = serreDifferential P i j 1 ∧
    serreNormalizedHomotopy (P := P) ha 1 * serreIdempotent P i j 1 =
      serreNormalizedHomotopy (P := P) ha 1 ∧
    serreDifferential P i j 0 * serreNormalizedHomotopy (P := P) ha 0 = serreIdempotent P i j 0 ∧
    serreNormalizedHomotopy (P := P) ha 1 * serreDifferential P i j 1 = serreIdempotent P i j 2 ∧
    serreNormalizedHomotopy (P := P) ha 0 * serreDifferential P i j 0 +
      serreDifferential P i j 1 * serreNormalizedHomotopy (P := P) ha 1 = serreIdempotent P i j 1 ∧
    serreDifferential P i j 0 * serreDifferential P i j 1 = 0 ∧
    serreNormalizedHomotopy (P := P) ha 1 * serreNormalizedHomotopy (P := P) ha 0 = 0 := by
  refine ⟨serreDifferential_zero_mul_serreIdempotent_one i j, ?_,
    serreDifferential_one_mul_serreIdempotent_two i j, ?_, ?_, ?_, ?_,
    serreDifferential_zero_mul_serreDifferential_one i j, ?_⟩
  · simp only [serreNormalizedHomotopy, Matrix.cons_val_zero, neg_mul, smul_mul_assoc,
      serreHomotopy_zero_mul_serreIdempotent_zero]
  · simp only [serreNormalizedHomotopy, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_mul_assoc, serreHomotopy_one_mul_serreIdempotent_one]
  · simp [serreNormalizedHomotopy, serreDifferential_zero_mul_serreHomotopy_zero ha, smul_smul]
  · simp [serreNormalizedHomotopy, serreHomotopy_one_mul_serreDifferential_one ha, smul_smul]
  · simp [serreNormalizedHomotopy, serreDifferential_one_mul_serreHomotopy_one ha, smul_smul]
  · simp [serreNormalizedHomotopy, serreHomotopy_one_mul_serreHomotopy_zero]

variable (P) in
/-- *The Serre decomposition for $`a_{ij} = -1`* (Khovanov–Lauda I, Proposition 2.13, here for any
entry $`a_{ji}`). In $`R = R_3`, the map $`(x, z) \mapsto x d_0 + t_{ij}^{-1} z \eta_1` is an
isomorphism of left $`R`-modules $`RE_0 \times RE_2 \simeq RE_1`, from
$`P(j i^{(2)}) \oplus P(i^{(2)} j)` to $`P(iji)`. Its inverse is
$`w \mapsto (-t_{ij}^{-1} w \eta_0, w d_1)`. -/
def serreEquiv (ha : A.cartan i j = -1) :
    ((Ideal.span {serreIdempotent P i j 0} : Ideal (QuiverHeckeAlgebra P 3)) ×
        (Ideal.span {serreIdempotent P i j 2} : Ideal (QuiverHeckeAlgebra P 3))) ≃ₗ[
          QuiverHeckeAlgebra P 3]
      (Ideal.span {serreIdempotent P i j 1} : Ideal (QuiverHeckeAlgebra P 3)) :=
  let ⟨hd₀, hη₀, hd₁, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  prodSpanSingletonLinearEquiv hd₀ hη₀ hd₁ hη₁ h₀ h₂ h₁ hdd hηη

@[simp]
theorem coe_serreEquiv_apply (ha : A.cartan i j = -1)
    (x : (Ideal.span {serreIdempotent P i j 0} : Ideal (QuiverHeckeAlgebra P 3)) ×
      (Ideal.span {serreIdempotent P i j 2} : Ideal (QuiverHeckeAlgebra P 3))) :
    (serreEquiv P ha x : QuiverHeckeAlgebra P 3) =
      (x.1 : QuiverHeckeAlgebra P 3) * serreDifferential P i j 0 +
        (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) •
          ((x.2 : QuiverHeckeAlgebra P 3) * serreHomotopy P i j 1) := by
  simp [serreEquiv, serreNormalizedHomotopy]

@[simp]
theorem coe_serreEquiv_symm_apply_fst (ha : A.cartan i j = -1)
    (w : (Ideal.span {serreIdempotent P i j 1} : Ideal (QuiverHeckeAlgebra P 3))) :
    (((serreEquiv P ha).symm w).1 : QuiverHeckeAlgebra P 3) =
      -((↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) •
        ((w : QuiverHeckeAlgebra P 3) * serreHomotopy P i j 0)) := by
  simp [serreEquiv, serreNormalizedHomotopy]

@[simp]
theorem coe_serreEquiv_symm_apply_snd (ha : A.cartan i j = -1)
    (w : (Ideal.span {serreIdempotent P i j 1} : Ideal (QuiverHeckeAlgebra P 3))) :
    (((serreEquiv P ha).symm w).2 : QuiverHeckeAlgebra P 3) =
      (w : QuiverHeckeAlgebra P 3) * serreDifferential P i j 1 := by
  simp [serreEquiv]

end Equiv

end TauCeti.KLR.QuiverHeckeAlgebra
