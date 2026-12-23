/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MurrayVonNeumann
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.KZero

import TauCeti.RingTheory.GrothendieckRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection monoid and $`K_0` of $`\mathbb{R}` and $`\mathbb{C}`

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, matrix projections of any sizes are Murray–von
Neumann equivalent exactly when they have the same rank
({name}`Matrix.isMurrayVonNeumannEquivalent_iff_rank_eq`). The rank therefore identifies the
projection monoid $`V(\mathbb{k})` with $`\mathbb{N}`, and its Grothendieck group, the projection
$`K_0`-group of $`\mathbb{k}`, with $`\mathbb{Z}`. Under these identifications the class of the
identity matrix of size $`n` is $`n`.

## Main definitions

* {forward}`TauCeti.ProjectionMonoid.rankAddEquiv`: $`V(\Bbbk) \simeq_{+} \mathbb{N}`, sending the
  class of a matrix projection to its rank, with inverse $`n \mapsto [1_n]`.
* {forward}`TauCeti.ProjectionKZero.rankAddEquiv`: $`K_0(\Bbbk) \simeq_{+} \mathbb{Z}`, the induced
  isomorphism of Grothendieck groups.

## Main statements

* {forward}`TauCeti.ProjectionMonoid.rankAddEquiv_mk` and
  {forward}`TauCeti.ProjectionKZero.rankAddEquiv_of_mk`: the isomorphisms send the class of $`p` to
  the rank of $`p`.
* {forward}`TauCeti.ProjectionKZero.rankAddEquiv_of_mk_one` and
  {forward}`TauCeti.ProjectionKZero.rankAddEquiv_symm_natCast`: the class of the identity matrix of
  size $`n` corresponds to $`n`.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, 2nd ed., Cambridge University Press (1998),
  Definitions 5.1.1, 5.1.2 and 5.3.1.
-/

public section

open Matrix Algebra

namespace TauCeti

variable (𝕜 : Type*) [RCLike 𝕜] {m : Type*} [Fintype m]

namespace ProjectionMonoid

/-- The rank of a representative, as a function on $`V(\mathbb{k})`. -/
private noncomputable def rankFun : ProjectionMonoid 𝕜 → ℕ :=
  lift (fun p _ ↦ p.rank) fun _ _ h ↦ h.rank_eq

private theorem rankFun_mk {p : Matrix m m 𝕜} (hp : IsStarProjection p) :
    rankFun 𝕜 (mk p hp) = p.rank := by
  rw [rankFun, lift_mk_of_equiv _ _ hp (Fintype.equivFin m)]
  exact (hp.isMurrayVonNeumannEquivalent_reindex _).rank_eq.symm

/-- *The projection monoid of $`\mathbb{R}` or $`\mathbb{C}` is $`\mathbb{N}`.* Sending the class of
a matrix projection to its rank is an isomorphism $`V(\Bbbk) \simeq_{+} \mathbb{N}`, with inverse
$`n \mapsto [1_n]`. -/
noncomputable def rankAddEquiv : ProjectionMonoid 𝕜 ≃+ ℕ where
  toFun := rankFun 𝕜
  invFun n := mk (1 : Matrix (Fin n) (Fin n) 𝕜) (.one _)
  left_inv x := by
    induction x using ind with
    | mk n p hp =>
      rw [rankFun_mk, mk_eq_mk_iff]
      exact (hp.isMurrayVonNeumannEquivalent_one rfl).symm
  right_inv n := by
    rw [rankFun_mk, rank_one, Fintype.card_fin]
  map_add' x y := by
    induction x using ind with | mk k p hp => ?_
    induction y using ind with | mk l q hq => ?_
    rw [← mk_fromBlocks, rankFun_mk, rankFun_mk, rankFun_mk,
      ((hp.isMurrayVonNeumannEquivalent_one rfl).fromBlocks
        (hq.isMurrayVonNeumannEquivalent_one rfl)).rank_eq]
    simp [fromBlocks_one, rank_one]

/-- The isomorphism $`V(\Bbbk) \simeq_{+} \mathbb{N}` sends the class of a matrix projection to its
rank. -/
@[simp]
theorem rankAddEquiv_mk {p : Matrix m m 𝕜} (hp : IsStarProjection p) :
    rankAddEquiv 𝕜 (mk p hp) = p.rank :=
  rankFun_mk 𝕜 hp

/-- The inverse of $`V(\Bbbk) \simeq_{+} \mathbb{N}` sends {lean}`n` to the class of the identity
matrix of size {lean}`n`. -/
@[simp]
theorem rankAddEquiv_symm_apply (n : ℕ) :
    (rankAddEquiv 𝕜).symm n = mk (1 : Matrix (Fin n) (Fin n) 𝕜) (.one _) :=
  (rfl)

end ProjectionMonoid

namespace ProjectionKZero

/-- *The projection $`K_0`-group of $`\mathbb{R}` or $`\mathbb{C}` is $`\mathbb{Z}`.* The
Grothendieck group of {name}`TauCeti.ProjectionMonoid.rankAddEquiv`, sending $`[p] - [q]` to
$`\operatorname{rank} p - \operatorname{rank} q`. -/
noncomputable def rankAddEquiv : ProjectionKZero 𝕜 ≃+ ℤ :=
  GrothendieckAddGroup.addEquivInt (ProjectionMonoid.rankAddEquiv 𝕜)

-- Not `@[simp]`: the simp normal form of `GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, so the left-hand side is not in simp normal form.
/-- The isomorphism $`K_0(\Bbbk) \simeq_{+} \mathbb{Z}` sends the class of a matrix projection to
its rank. -/
theorem rankAddEquiv_of_mk {p : Matrix m m 𝕜} (hp : IsStarProjection p) :
    rankAddEquiv 𝕜 (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp)) = p.rank := by
  rw [rankAddEquiv, GrothendieckAddGroup.addEquivInt_of, ProjectionMonoid.rankAddEquiv_mk]

/-- The isomorphism $`K_0(\Bbbk) \simeq_{+} \mathbb{Z}` sends the class of the identity matrix of
size {lean}`n` to {lean}`n`. -/
theorem rankAddEquiv_of_mk_one (n : ℕ) :
    rankAddEquiv 𝕜 (GrothendieckAddGroup.of
      (ProjectionMonoid.mk (1 : Matrix (Fin n) (Fin n) 𝕜) (.one _))) = n := by
  rw [rankAddEquiv_of_mk, rank_one, Fintype.card_fin]

/-- The inverse of $`K_0(\Bbbk) \simeq_{+} \mathbb{Z}` sends {lean}`n` to the class of the identity
matrix of size {lean}`n`. -/
@[simp]
theorem rankAddEquiv_symm_natCast (n : ℕ) :
    (rankAddEquiv 𝕜).symm n =
      GrothendieckAddGroup.of (ProjectionMonoid.mk (1 : Matrix (Fin n) (Fin n) 𝕜) (.one _)) :=
  GrothendieckAddGroup.addEquivInt_symm_natCast _ n

end ProjectionKZero

end TauCeti
