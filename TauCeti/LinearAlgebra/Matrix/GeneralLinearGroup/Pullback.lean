/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Pullback
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RingTheory.LocalRing.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible matrices and algebraic $`K_1` of a fibre product of rings

Let $`\pi_1 \colon A_1 \to Q` and $`\pi_2 \colon A_2 \to Q` be ring homomorphisms and let
$`D = A_1 \times_Q A_2`, that is {name}`RingHom.pullback` of $`\pi_1` and $`\pi_2` be their fibre
product, with projections $`p_1 \colon D \to A_1` and $`p_2 \colon D \to A_2`. Matrices over $`D`
are pairs of matrices over $`A_1` and $`A_2` which agree over $`Q`
({name}`RingHom.pullbackMatrixEquiv`), and so are invertible matrices:

```
GLₙ(D) ≃* GLₙ(A₁) ×_{GLₙ(Q)} GLₙ(A₂).
```

When at least one of $`\pi_1` and $`\pi_2` is surjective, $`D` with $`p_1`, $`p_2` is a _Milnor
square_, and algebraic $`K_1` satisfies the first exactness statement of the Mayer–Vietoris sequence

```
K₁(D) ──(p₁, p₂)──▶ K₁(A₁) × K₁(A₂) ──(x, y) ↦ π₁(x) / π₂(y)──▶ K₁(Q),
```

namely: a pair of classes $`(x, y)` with $`\pi_1(x) = \pi_2(y)` in $`K_1(Q)` comes from a class of
$`K_1(D)`. After stabilizing representatives $`u` and $`v` of $`x` and $`y` to a common size,
$`\pi_1(u)^{-1} \pi_2(v)` becomes elementary over $`Q`. Say $`\pi_1` is surjective. Elementary
matrices lift through surjections
({name}`RingHom.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq`), so there is an elementary
$`e` over $`A_1` with $`\pi_1(e) = \pi_1(u)^{-1} \pi_2(v)`. Then $`\pi_1(u e) = \pi_2(v)`, so
$`(u e, v)` is an invertible matrix over $`D`, and its class maps to $`([u e], [v]) = (x, y)`.
Surjectivity of one leg is used only to lift this elementary matrix.

The composite of the two maps is trivial for every commutative square, with no surjectivity
assumption ({forward}`TauCeti.AlgebraicK1.map_pullback_comm_sq`). Injectivity of
$`K_1(D) \to K_1(A_1) \times K_1(A_2)` is not claimed, and is false in general.

## Main definitions

* {forward}`RingHom.pullbackGLEquiv`: the isomorphism of $`\operatorname{GL}_n(A_1 \times_Q A_2)`
  with the fibre product subgroup of $`\operatorname{GL}_n(A_1) \times \operatorname{GL}_n(A_2)`.

## Main results

* {forward}`TauCeti.AlgebraicK1.map_pullback_comm_sq`: the square of algebraic $`K_1` groups induced
  by the fibre product square commutes.
* {forward}`TauCeti.AlgebraicK1.mayerVietoris_exact`: exactness of
  $`K_1(A_1 \times_Q A_2) \to K_1(A_1) \times K_1(A_2) \to K_1(Q)` at the middle term, when $`\pi_1`
  or $`\pi_2` is surjective.

## References

* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §§2–4
  and Theorem 6.4.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Theorem 2.6.
-/

public section

noncomputable section

open Matrix

/-! ## Invertible matrices over a fibre product -/

namespace RingHom

variable {R S T : Type*} [Ring R] [Ring S] [Semiring T] (f : R →+* T) (g : S →+* T)
  (n : Type*) [Fintype n] [DecidableEq n]

/-- *Invertible matrices over a fibre product.* $`\operatorname{GL}_n(R \times_T S)` is isomorphic
to the subgroup of pairs $`(u_1, u_2)` in $`\operatorname{GL}_n(R) \times \operatorname{GL}_n(S)`
whose images in $`\operatorname{GL}_n(T)` agree, by sending an invertible matrix to its two
entrywise projections. This is {name}`RingHom.pullbackUnitsEquiv` for the matrix rings, transported
along {name}`RingHom.pullbackMatrixEquiv`. -/
def pullbackGLEquiv :
    GL n (f.pullback g) ≃*
      ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S))) :=
  (Units.mapEquiv (pullbackMatrixEquiv f g (n := n)).toMulEquiv).trans
    ((f.mapMatrix (m := n)).pullbackUnitsEquiv (g.mapMatrix (m := n)))

variable {n}

/-- The first component of {name}`pullbackGLEquiv` is the entrywise first projection. -/
@[simp]
theorem coe_pullbackGLEquiv_apply_fst (u : GL n (f.pullback g)) :
    ((pullbackGLEquiv f g n u : GL n R × GL n S).1 : GL n R) =
      Units.map
        ((f.pullbackFst g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n R) u := by
  ext i j
  simp [pullbackGLEquiv]

/-- The second component of {name}`pullbackGLEquiv` is the entrywise second projection. -/
@[simp]
theorem coe_pullbackGLEquiv_apply_snd (u : GL n (f.pullback g)) :
    ((pullbackGLEquiv f g n u : GL n R × GL n S).2 : GL n S) =
      Units.map
        ((f.pullbackSnd g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n S) u := by
  ext i j
  simp [pullbackGLEquiv]

/-- The invertible matrix over $`R \times_T S` glued from a compatible pair $`(u_1, u_2)` projects
to $`u_1` over {lean}`R`. -/
@[simp]
theorem unitsMap_pullbackFst_pullbackGLEquiv_symm
    (v : ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S)))) :
    Units.map ((f.pullbackFst g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n R)
        ((pullbackGLEquiv f g n).symm v) = v.val.1 := by
  rw [← coe_pullbackGLEquiv_apply_fst, MulEquiv.apply_symm_apply]

/-- The invertible matrix over $`R \times_T S` glued from a compatible pair $`(u_1, u_2)` projects
to $`u_2` over {lean}`S`. -/
@[simp]
theorem unitsMap_pullbackSnd_pullbackGLEquiv_symm
    (v : ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S)))) :
    Units.map ((f.pullbackSnd g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n S)
        ((pullbackGLEquiv f g n).symm v) = v.val.2 := by
  rw [← coe_pullbackGLEquiv_apply_snd, MulEquiv.apply_symm_apply]

end RingHom

/-! ## The Mayer–Vietoris sequence of algebraic $`K_1` -/

namespace TauCeti.AlgebraicK1

variable {A₁ A₂ Q : Type*} [Ring A₁] [Ring A₂] [Ring Q] (π₁ : A₁ →+* Q) (π₂ : A₂ →+* Q)

/-- The square of algebraic $`K_1` groups induced by the fibre product square of rings commutes:
$`K_1(\pi_1) \circ K_1(p_1) = K_1(\pi_2) \circ K_1(p_2)` on $`K_1(A_1 \times_Q A_2)`. -/
theorem map_pullback_comm_sq :
    (map π₁).comp (map (π₁.pullbackFst π₂)) = (map π₂).comp (map (π₁.pullbackSnd π₂)) := by
  rw [← map_comp, ← map_comp, RingHom.pullback_comm_sq]

/-- Two invertible matrices over {lean}`A₁` and {lean}`A₂` of the same size whose images over
{lean}`Q` agree define a pair of classes coming from $`K_1(A_1 \times_Q A_2)`. -/
private theorem mk_prod_mk_mem_range {k : ℕ} {u : GL (Fin k) A₁} {v : GL (Fin k) A₂}
    (h : Units.map (π₁.mapMatrix (m := Fin k)).toMonoidHom u =
      Units.map (π₂.mapMatrix (m := Fin k)).toMonoidHom v) :
    (mk A₁ k u, mk A₂ k v) ∈
      ((map (π₁.pullbackFst π₂)).prod (map (π₁.pullbackSnd π₂))).range := by
  refine ⟨mk _ k ((π₁.pullbackGLEquiv π₂ (Fin k)).symm ⟨(u, v), h⟩), ?_⟩
  simp

/-- *Exactness of the Mayer–Vietoris sequence of algebraic $`K_1` at $`K_1(A_1) \times K_1(A_2)`.*
For ring homomorphisms {lean}`π₁ : A₁ →+* Q` and {lean}`π₂ : A₂ →+* Q`, at least one of which is
surjective, a pair of classes $`(x, y)` with $`K_1(\pi_1) x = K_1(\pi_2) y` is
$`(K_1(p_1) z, K_1(p_2) z)` for some class $`z` of the fibre product $`A_1 \times_Q A_2`, where
$`p_1` and $`p_2` are its two projections; and conversely. In the multiplicative notation of
{name}`TauCeti.AlgebraicK1`, the kernel of $`(x, y) \mapsto K_1(\pi_1) x / K_1(\pi_2) y` is the
range of $`z \mapsto (K_1(p_1) z, K_1(p_2) z)`. -/
theorem mayerVietoris_exact (h : Function.Surjective π₁ ∨ Function.Surjective π₂) :
    ((map π₁).comp (MonoidHom.fst _ _) / (map π₂).comp (MonoidHom.snd _ _)).ker =
      ((map (π₁.pullbackFst π₂)).prod (map (π₁.pullbackSnd π₂))).range := by
  refine le_antisymm ?_ ?_
  · rintro ⟨x, y⟩ hxy
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one] at hxy
    -- Represent `x` and `y` by invertible matrices of a common size `m`.
    obtain ⟨m₁, u₀, rfl⟩ := exists_mk x
    obtain ⟨m₂, v₀, rfl⟩ := exists_mk y
    rw [← mk_stabilizeGL (le_max_left m₁ m₂) u₀, ← mk_stabilizeGL (le_max_right m₁ m₂) v₀] at hxy ⊢
    generalize stabilizeGL A₁ (le_max_left m₁ m₂) u₀ = u at hxy ⊢
    generalize stabilizeGL A₂ (le_max_right m₁ m₂) v₀ = v at hxy ⊢
    -- Over `Q`, the two images differ by an elementary matrix after stabilizing to size `k`.
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
      map_mk, mk_eq_mk_iff] at hxy
    obtain ⟨k, hk, he⟩ := hxy
    rw [← mk_stabilizeGL hk u, ← mk_stabilizeGL hk v]
    rw [map_mul, map_inv, stabilizeGL_map, stabilizeGL_map] at he
    -- Lift the elementary matrix along the surjective leg and correct that leg's matrix by it.
    rcases h with h₁ | h₂
    · obtain ⟨e, he₁, hπe⟩ :=
        π₁.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq h₁ he
      have hmem := mk_prod_mk_mem_range π₁ π₂ (u := stabilizeGL A₁ hk u * e)
        (v := stabilizeGL A₂ hk v) (by rw [map_mul, hπe, mul_inv_cancel_left])
      rwa [map_mul, elementarySubgroup_le_ker_mk k he₁, mul_one] at hmem
    · obtain ⟨e, he₂, hπe⟩ :=
        π₂.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq h₂ (inv_mem he)
      have hmem := mk_prod_mk_mem_range π₁ π₂ (u := stabilizeGL A₁ hk u)
        (v := stabilizeGL A₂ hk v * e) (by rw [map_mul, hπe, _root_.mul_inv_rev, inv_inv,
          mul_inv_cancel_left])
      rwa [map_mul, elementarySubgroup_le_ker_mk k he₂, mul_one] at hmem
  · rintro _ ⟨z, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one]
    exact DFunLike.congr_fun (map_pullback_comm_sq π₁ π₂) z

end TauCeti.AlgebraicK1
