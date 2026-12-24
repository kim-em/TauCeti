/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.NearestUnitary
public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The nearest-point retraction onto $`U(n)` is the unitary polar factor

For a closed subgroup $`G` of $`U(n)`, the nearest-point retraction $`\pi_G` =
{name}`ClosedSubgroup.matrixNearestPoint` sends an invertible matrix $`A = P U`
($`P = \sqrt{A A^{\mathsf{H}}}` positive definite, $`U` unitary) to its unitary polar factor $`U`
whenever $`U \in G`, in particular for $`G = U(n)`
({forward}`ClosedSubgroup.matrixNearestPoint_eq_polarUnitary`); equivalently
$`\pi_{U(n)}(M) = M (M^{\mathsf{H}} M)^{-1/2}` for invertible $`M`. More generally $`\pi_G M = U`
for every unitary $`U \in G` with $`U^{\mathsf{H}} M` positive definite
({forward}`ClosedSubgroup.matrixNearestPoint_eq_of_posDef`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- *$`\pi_G` through a positive factor.* If {lean}`U` is a unitary matrix in {lean}`G` and
$`U^{\mathsf{H}} M` is positive definite, then $`\pi_G M = U`. -/
theorem matrixNearestPoint_eq_of_posDef {M U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜)
    (hUG : (⟨U, hU⟩ : Matrix.unitaryGroup n 𝕜) ∈ G) (hP : (Uᴴ * M).PosDef) :
    G.matrixNearestPoint M = U := by
  obtain ⟨g, -, hgM⟩ := G.matrixNearestPoint_mem M
  have hmin : dist M (G.matrixNearestPoint M) ≤ dist M U :=
    G.isMinOn_matrixNearestPoint M ⟨⟨U, hU⟩, hUG, rfl⟩
  rw [← hgM] at hmin ⊢
  rw [dist_eq_norm, dist_eq_norm] at hmin
  exact Matrix.eq_of_frobenius_norm_sub_le_of_posDef hU g.property hP hmin

/-- *$`\pi_G` is the unitary polar factor.* If the unitary factor $`U` of the polar decomposition
$`A = P U` of an invertible matrix {lean}`A` lies in {lean}`G` (for instance if {lean}`G` is all of
$`U(n)`), then $`\pi_G A = U`. -/
theorem matrixNearestPoint_eq_polarUnitary (A : GL n 𝕜) (hA : Units.polarUnitary A ∈ G) :
    G.matrixNearestPoint A = (Units.polarUnitary A : Matrix.unitaryGroup n 𝕜) :=
  G.matrixNearestPoint_eq_of_posDef (Units.polarUnitary A).property hA
    (Matrix.GeneralLinearGroup.posDef_conjTranspose_polarUnitary_mul A)

end ClosedSubgroup
