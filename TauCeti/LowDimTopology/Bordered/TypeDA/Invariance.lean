/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Composition
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy invariance of the box tensor product with a type $`DA` bimodule in the type $`D`
structure

Let $`B` be a differential algebra over a ring of characteristic two, $`P = {}^B P_A` a type $`DA`
bimodule and $`N` and $`N'` type $`D` structures over $`A`. For the differential and homotopy
identities, assume that the operations of $`P` vanish from some arity on or that the generators
of $`N` and $`N'` admit heights strictly increasing along nonzero coefficients.

A matrix $`F` from $`N` to $`N'` induces the morphism $`P \boxtimes F` from $`P \boxtimes N` to
$`P \boxtimes N'` ({name}`TauCeti.TypeDAStructure.boxMorphism`). This assignment commutes with the
morphism differential ({module}`TauCeti.LowDimTopology.Bordered.TypeDA.Morphism`) and preserves
composition of cycles up to the homotopy $`P \boxtimes (F, G)`
({module}`TauCeti.LowDimTopology.Bordered.TypeDA.Composition`). This file uses strict units to prove
homotopy invariance of the box tensor product $`P \boxtimes_I N` over the idempotents
({name}`TauCeti.TypeDAStructure.boxTensorTypeD`).

* *Strict units.* A type $`DA` bimodule compatible with right idempotents $`\operatorname{idemA}`
  ({name}`TauCeti.TypeDAStructure.IsRightIdemCompatible`) is *strictly unital*
  ({name}`TauCeti.TypeDAStructure.IsStrictlyUnital`, in
  {module}`TauCeti.LowDimTopology.Bordered.TypeDA.Basic`) when
  $`\delta^1_2(y, \iota(s)) = \iota(\operatorname{idem}(y)) \otimes y` if $`s` is the right
  idempotent $`\operatorname{idemA}(y)` of $`y`, and $`0` otherwise, and the operations
  $`\delta^1_{n+1}` with $`n \ge 2` vanish as soon as one input is an idempotent $`\iota s`. This is
  the condition $`\delta^1_2(y, 1) = 1 \otimes y`, $`\delta^1_{n+1}(y, \ldots, 1, \ldots) = 0` for
  $`n \ge 2` of Lipshitz, Ozsváth and Thurston, stated over the ring of idempotents. The identity
  bimodule $`[I]` is strictly unital
  ({name (scope := "TauCeti.LowDimTopology.Bordered.TypeDA.Identity")}`TauCeti.TypeDAStructure.isStrictlyUnital_identity`).
* *$`P \boxtimes id = id`.* For a strictly unital bimodule, the only path contributing to
  $`P \boxtimes id` is the single step through the identity morphism
  $`id(x, x) = \iota(\operatorname{idem}(x))`, so $`P \boxtimes id` is the diagonal matrix of the
  idempotents $`\iota(\operatorname{idem}(y))` on the generators $`(y, x)` with
  $`\operatorname{idemA}(y) = \operatorname{idem}(x)`, and zero on the others
  ({forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.boxMorphism_idMorphism_apply`). No boundedness
  is needed.
* *Restriction to $`P \boxtimes_I N`.* Assume that $`P` is compatible with right idempotents
  $`\operatorname{idemA}` and the idempotents of $`A` are orthogonal. For a morphism $`F`, the
  morphism $`P \boxtimes F` never leads to a generator $`(y', x')` with
  $`\operatorname{idemA}(y') \ne \operatorname{idem}(x')`. The last entry along each path ends at
  $`x'`, and right linearity over the idempotents makes it act through
  $`\iota(\operatorname{idem}(x')) \cdot \iota(\operatorname{idemA}(y')) = 0`
  ({forward}`TauCeti.TypeDAStructure.boxMorphism_eq_zero_of_isRightIdemCompatible`). So
  $`P \boxtimes F` restricts to a morphism $`P \boxtimes_I F` from $`P \boxtimes_I N` to
  $`P \boxtimes_I N'` ({forward}`TauCeti.TypeDAStructure.boxTensorMorphism`,
  {name}`TauCeti.TypeDStructure.submatrix_mem_morphisms`), products of such morphisms only pass
  through generators with matching idempotents
  ({forward}`TauCeti.TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism`), restriction commutes
  with the differential of morphisms
  ({name}`TauCeti.TypeDStructure.morphismDifferential_submatrix`), and so
  $`\partial(P \boxtimes_I F) = P \boxtimes_I \partial F`. For a strictly unital bimodule,
  $`P \boxtimes_I id` is the identity morphism of $`P \boxtimes_I N`
  ({forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.boxTensorMorphism_idMorphism`).
* *Homotopy invariance.* In addition to the restriction hypotheses, assume $`P` is strictly unital.
  Let $`F` from $`N` to $`N'` and $`G` from $`N'` to $`N` be homomorphisms, and let $`H` be a
  morphism with $`\partial H = F \cdot G + id`. Adding the relations
  $`\partial(P \boxtimes (F, G)) = (P \boxtimes F) \cdot (P \boxtimes G) + P \boxtimes (F \cdot G)`
  and $`\partial(P \boxtimes H) = P \boxtimes (F \cdot G) + P \boxtimes id` cancels
  $`P \boxtimes (F \cdot G)` in characteristic two, and restricting to the generators with matching
  idempotents gives

  $`(P \boxtimes_I F) \cdot (P \boxtimes_I G) + id = \partial(P \boxtimes (F, G)|_I + P \boxtimes_I H)`

  ({forward (full := TauCeti.TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero)}`TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero`,
  {forward (full := TauCeti.TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_lt)}`TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_lt`),
  where the restriction $`P \boxtimes (F, G)|_I` is a morphism of $`P \boxtimes_I N`
  ({forward}`TauCeti.TypeDAStructure.submatrix_boxCompHomotopy_mem_morphisms`), as
  $`P \boxtimes_I H` is ({forward}`TauCeti.TypeDAStructure.boxTensorMorphism_mem_morphisms`). On all
  generators, the composite identity holds for arbitrary cycles $`F` and $`G`. To show that
  $`P \boxtimes (F, G)` vanishes at mismatched outputs, the restriction argument uses that both $`F`
  and $`G` are morphisms over the original idempotents and that $`\partial G = 0`
  ({forward}`TauCeti.TypeDAStructure.boxCompHomotopy_eq_zero_of_isRightIdemCompatible`). Applied
  also with the roles of $`N` and $`N'` exchanged, a homotopy equivalence from $`N` to $`N'` induces
  a homotopy equivalence from $`P \boxtimes_I N` to $`P \boxtimes_I N'`.

## Main definitions

* {forward}`TauCeti.TypeDAStructure.boxTensorMorphism`: the morphism $`P \boxtimes_I F` from
  $`P \boxtimes_I N` to $`P \boxtimes_I N'`.

## Main results

* {forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.boxMorphism_idMorphism_apply` and
  {forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.boxTensorMorphism_idMorphism`:
  $`P \boxtimes id = id`.
* {forward}`TauCeti.TypeDAStructure.boxMorphism_eq_zero_of_isRightIdemCompatible`: $`P \boxtimes F`
  does not lead to generators with mismatched idempotents.
* {forward}`TauCeti.TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism`:
  $`(P \boxtimes_I F) \cdot (P \boxtimes_I G)` is the restriction of
  $`(P \boxtimes F) \cdot (P \boxtimes G)`.
* {forward}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorMorphism_of_coeff_eq_zero` and
  {forward}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorMorphism_of_lt`:
  $`\partial(P \boxtimes_I F) = P \boxtimes_I \partial F`.
* {forward}`TauCeti.TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero`
  and
  {forward}`TauCeti.TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_lt`:
  homotopy invariance of $`P \boxtimes_I N` in $`N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 2
  (strictly unital type $`DA` bimodules over $`\mathbb{F}_2`, and the invariance of box tensor
  products under homotopy equivalences).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (strictly unital type $`DA` bimodules and the functoriality of their box tensor products).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  {T : Type*} {ιA : T → A} {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X'] (P : TypeDAStructure dA dB ιB Y)

/-! ### $`P \boxtimes id` for strictly unital bimodules -/

section StrictUnit

variable {P} [DecidableEq Y] [DecidableEq T] {idemA : Y → T}

/-- *$`P \boxtimes id = id` for a strictly unital bimodule.* The coefficient of $`P \boxtimes id`
from $`(y, x)` to $`(y', x')` is $`\iota_B(\operatorname{idem}(y))` when the two generators agree
and $`\operatorname{idemA}(y) = \operatorname{idem}(x)`, and $`0` otherwise: every path through the
identity morphism $`id(x, x) = \iota_A(\operatorname{idem}(x))` carries an idempotent input, so only
the single step $`\delta^1_2(y, \iota_A(\operatorname{idem}(x)))` survives. -/
theorem IsStrictlyUnital.boxMorphism_idMorphism_apply (hPu : P.IsStrictlyUnital ιA idemA)
    (N : TypeDStructure dA ιA X) (p q : Y × X) :
    P.boxMorphism N N N.idMorphism p q =
      if p = q ∧ idemA p.1 = N.idem p.2 then ιB (P.idem p.1) else 0 := by
  -- Each entry of `fromBlocks 0 id 0 0` is `0` or an idempotent.
  have hentry (u v : X ⊕ X) : Matrix.fromBlocks 0 N.idMorphism 0 0 u v = 0 ∨
      ∃ s, Matrix.fromBlocks 0 N.idMorphism 0 0 u v = ιA s := by
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, true_or, TypeDStructure.idMorphism_apply]
    split_ifs
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  rw [boxMorphism_apply, finsum_eq_single _ 1 fun n hn => ?_]
  · -- The single step from `x` to `x'`, through `id x x'`.
    set v : Fin 2 → X ⊕ X := ![Sum.inl p.2, Sum.inr q.2]
    have hv (r : Fin 2 → X ⊕ X) (hr : r ≠ v) :
        ¬(r 0 = Sum.inl p.2 ∧ r (Fin.last 1) = Sum.inr q.2) := fun h => hr <| funext fun t => by
      fin_cases t
      exacts [h.1, h.2]
    rw [Fin.sum_univ_one, Fintype.sum_eq_single v fun r hr => ite_eq_right (hv r hr),
      ite_eq_left ⟨rfl, rfl⟩]
    have hstep : (fun t : Fin 1 => Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N.coeff)
        0 (Matrix.fromBlocks 0 N.idMorphism 0 0) t (v t.castSucc) (v t.succ)) =
        fun _ => N.idMorphism p.2 q.2 := by
      funext t
      rw [Fin.fin_one_eq_zero t, Function.update_self]
      simp [v]
    rw [hstep, TypeDStructure.idMorphism_apply]
    by_cases hx : p.2 = q.2
    · rw [ite_eq_left hx, hPu.coeff_one_apply]
      simp only [Prod.ext_iff, hx, and_true]
    · rw [ite_eq_right hx, MultilinearMap.map_coord_zero _ 0 rfl, Matrix.zero_apply,
        ite_eq_right fun h => hx (congrArg Prod.snd h.1)]
  · -- Paths of length `0` have no step, and longer ones an idempotent input to `δ¹_{n+1}`.
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 0 := by omega
      simp
    · refine sum_eq_zero fun l _ => sum_eq_zero fun r _ => ?_
      split_ifs
      · rcases hentry (r l.castSucc) (r l.succ) with h0 | ⟨s, hs⟩
        · rw [MultilinearMap.map_coord_zero _ l (by simp only [Function.update_self]; exact h0),
            Matrix.zero_apply]
        · rw [hPu.coeff_eq_zero hn2 _ l s (by simp only [Function.update_self]; exact hs),
            Matrix.zero_apply]
      · rfl

end StrictUnit

/-! ### The box tensor product of morphisms over the idempotents -/

section BoxTensor

variable {X'' : Type*} [Fintype X''] [DecidableEq X''] {P} {idemA : Y → T}

/-- *$`P \boxtimes F` does not lead to generators with mismatched idempotents.* If {lean}`P` is
compatible with right idempotents {lean}`idemA`, the idempotents of {lean}`A` are orthogonal and
{lean}`F` is a morphism from {lean}`N` to {lean}`N'`, the coefficient of $`P \boxtimes F` to a
generator $`(y', x')` with $`\operatorname{idemA}(y') \ne \operatorname{idem}(x')` vanishes: the
last entry along each path is a coefficient of {lean}`F` or of {lean}`N'` into $`x'`, which
$`\iota_A(\operatorname{idemA}(y'))` annihilates on the right. -/
theorem boxMorphism_eq_zero_of_isRightIdemCompatible (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (N : TypeDStructure dA ιA X)
    {N' : TypeDStructure dA ιA X'} {F : Matrix X X' A} (hF : F ∈ TypeDStructure.morphisms N N')
    (p : Y × X) {q : Y × X'} (hq : idemA q.1 ≠ N'.idem q.2) : P.boxMorphism N N' F p q = 0 := by
  rw [boxMorphism_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun n => sum_eq_zero fun l _ => sum_eq_zero fun r _ => ?_
  split_ifs with hr
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := l.pos; omega⟩
    -- Each entry into `x'` absorbs `ιA (idem x')` on the right.
    have hlast (t : Fin (m + 1)) (u : X ⊕ X') :
        Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
            (Matrix.fromBlocks 0 F 0 0) t u (Sum.inr q.2) * ιA (N'.idem q.2) =
          Function.update (fun _ => Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
            (Matrix.fromBlocks 0 F 0 0) t u (Sum.inr q.2) := by
      rcases eq_or_ne t l with rfl | htl
      · rw [Function.update_self]
        rcases u with u | u
        · simp [(TypeDStructure.mem_morphisms_iff.mp hF u q.2).2]
        · simp
      · rw [Function.update_of_ne htl]
        rcases u with u | u <;> simp [N'.coeff_mul_idem]
    rw [← hP.coeff_update_last_mul, MultilinearMap.map_coord_zero _ (Fin.last m),
      Matrix.zero_apply]
    simp only [Function.update_self, Fin.succ_last, hr.2]
    rw [← hlast, mul_assoc, hιA _ _ (Ne.symm hq), mul_zero]
  · rfl

/-- *$`P \boxtimes (F, G)` does not lead to generators with mismatched idempotents*, for a morphism
{lean}`F` and a homomorphism {lean}`G`: it is a component of the morphism
$`P \boxtimes \operatorname{fromCols}(F, 0)` into the box tensor product with the mapping cone of
{lean}`G` ({name}`TauCeti.TypeDAStructure.boxCompHomotopy_eq_boxMorphism`). -/
theorem boxCompHomotopy_eq_zero_of_isRightIdemCompatible (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (N : TypeDStructure dA ιA X)
    {N' : TypeDStructure dA ιA X'} {N'' : TypeDStructure dA ιA X''} {F : Matrix X X' A}
    (hF : F ∈ TypeDStructure.morphisms N N') {G : Matrix X' X'' A}
    (hG : G ∈ TypeDStructure.morphisms N' N'')
    (hG' : TypeDStructure.morphismDifferential N' N'' G = 0) (p : Y × X) {q : Y × X''}
    (hq : idemA q.1 ≠ N''.idem q.2) : P.boxCompHomotopy N N' N'' F G p q = 0 := by
  rw [P.boxCompHomotopy_eq_boxMorphism N F hG hG']
  refine boxMorphism_eq_zero_of_isRightIdemCompatible hP hιA N
    (TypeDStructure.mem_morphisms_iff.mpr fun x z => ?_) p (by simpa using hq)
  rcases z with z | z
  · simp [TypeDStructure.mem_morphisms_iff.mp hF x z]
  · simp

variable (N : TypeDStructure dA ιA X) (N' : TypeDStructure dA ιA X') (idemA) in
/-- The *morphism $`P \boxtimes_I F`* from $`P \boxtimes_I N` to $`P \boxtimes_I N'` induced by a
matrix {lean}`F` from {lean}`N` to {lean}`N'`: the morphism $`P \boxtimes F`
({name}`TauCeti.TypeDAStructure.boxMorphism`) restricted to the generators $`(y, x)` with matching
idempotents $`\operatorname{idemA}(y) = \operatorname{idem}(x)`. -/
noncomputable def boxTensorMorphism (F : Matrix X X' A) :
    Matrix {p : Y × X // idemA p.1 = N.idem p.2} {q : Y × X' // idemA q.1 = N'.idem q.2} B :=
  (P.boxMorphism N N' F).submatrix Subtype.val Subtype.val

variable {N : TypeDStructure dA ιA X} {N' : TypeDStructure dA ιA X'}
  {N'' : TypeDStructure dA ιA X''}

@[simp]
theorem boxTensorMorphism_apply (F : Matrix X X' A) (p : {p : Y × X // idemA p.1 = N.idem p.2})
    (q : {q : Y × X' // idemA q.1 = N'.idem q.2}) :
    P.boxTensorMorphism idemA N N' F p q = P.boxMorphism N N' F p q :=
  (rfl)

variable [DecidableEq T]

/-- *Products of the morphisms $`P \boxtimes_I F`.* If {lean}`P` is compatible with right
idempotents {lean}`idemA`, the idempotents of {lean}`A` are orthogonal and {lean}`F` is a morphism
from {lean}`N` to {lean}`N'`, then $`(P \boxtimes_I F) \cdot (P \boxtimes_I G)` is the restriction
of $`(P \boxtimes F) \cdot (P \boxtimes G)` to the generators with matching idempotents: the product
only passes through such generators, since $`P \boxtimes F` does not lead to the others
({name}`TauCeti.TypeDAStructure.boxMorphism_eq_zero_of_isRightIdemCompatible`). -/
theorem boxTensorMorphism_mul_boxTensorMorphism (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) {F : Matrix X X' A}
    (hF : F ∈ TypeDStructure.morphisms N N') (G : Matrix X' X'' A) :
    P.boxTensorMorphism idemA N N' F * P.boxTensorMorphism idemA N' N'' G =
      (P.boxMorphism N N' F * P.boxMorphism N' N'' G).submatrix Subtype.val Subtype.val :=
  (Matrix.submatrix_val_mul_of_forall (r := fun p : Y × X => idemA p.1 = N.idem p.2)
    (s := fun q : Y × X' => idemA q.1 = N'.idem q.2) (P.boxMorphism N N' F)
    (P.boxMorphism N' N'' G)
    (Subtype.val : {q : Y × X'' // idemA q.1 = N''.idem q.2} → Y × X'')
    fun p _ _ hq => boxMorphism_eq_zero_of_isRightIdemCompatible hP hιA N hF p hq).symm

variable [CharP R 2]

/-- *$`P \boxtimes_I F` is a morphism* from $`P \boxtimes_I N` to $`P \boxtimes_I N'`. -/
theorem boxTensorMorphism_mem_morphisms (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (F : Matrix X X' A) :
    P.boxTensorMorphism idemA N N' F ∈
      TypeDStructure.morphisms (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N' hP hιA hdB hN') := by
  rw [boxTensorTypeD_eq_restrict, boxTensorTypeD_eq_restrict, boxTensorMorphism]
  exact TypeDStructure.submatrix_mem_morphisms (P.boxMorphism_mem_morphisms N N' hdB hN hN' F)

/-- *The restriction of $`P \boxtimes (F, G)` is a morphism* from $`P \boxtimes_I N` to
$`P \boxtimes_I N''`. -/
theorem submatrix_boxCompHomotopy_mem_morphisms (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN'' : N''.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (F : Matrix X X' A)
    (G : Matrix X' X'' A) :
    (P.boxCompHomotopy N N' N'' F G).submatrix Subtype.val Subtype.val ∈
      TypeDStructure.morphisms (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N'' hP hιA hdB hN'') := by
  rw [boxTensorTypeD_eq_restrict, boxTensorTypeD_eq_restrict]
  exact TypeDStructure.submatrix_mem_morphisms
    (P.boxCompHomotopy_mem_morphisms N N' N'' hdB hN hN'' F G)

/-- *$`P \boxtimes_I id = id` for a strictly unital bimodule*: the morphism induced by the identity
morphism of {lean}`N` is the identity morphism of $`P \boxtimes_I N`. -/
theorem IsStrictlyUnital.boxTensorMorphism_idMorphism [DecidableEq Y]
    (hPu : P.IsStrictlyUnital ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    P.boxTensorMorphism idemA N N N.idMorphism =
      (P.boxTensorTypeD N hP hιA hdB hN).idMorphism := by
  ext p q
  rw [boxTensorMorphism_apply, hPu.boxMorphism_idMorphism_apply, TypeDStructure.idMorphism_apply,
    boxTensorTypeD_idem]
  by_cases hpq : p = q
  · rw [ite_eq_left ⟨congrArg Subtype.val hpq, p.property⟩, ite_eq_left hpq]
  · rw [ite_eq_right fun h => hpq (Subtype.ext h.1), ite_eq_right hpq]

/-- The core of
{forward}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorMorphism_of_coeff_eq_zero` and
{forward}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorMorphism_of_lt`: restricting
$`\partial(P \boxtimes F) = P \boxtimes \partial F` to the generators with matching idempotents. -/
private theorem morphismDifferential_boxTensorMorphism_of_eq
    (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' A}
    (hF : F ∈ TypeDStructure.morphisms N N')
    (h : TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N' hdB hN')
        (P.boxMorphism N N' F) =
      P.boxMorphism N N' (TypeDStructure.morphismDifferential N N' F)) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N' hP hιA hdB hN') (P.boxTensorMorphism idemA N N' F) =
      P.boxTensorMorphism idemA N N' (TypeDStructure.morphismDifferential N N' F) := by
  rw [boxTensorTypeD_eq_restrict, boxTensorTypeD_eq_restrict, boxTensorMorphism, boxTensorMorphism,
    TypeDStructure.morphismDifferential_submatrix _ (F := P.boxMorphism N N' F)
      (hF := fun p q _ hq => boxMorphism_eq_zero_of_isRightIdemCompatible hP hιA N hF p hq), h]

/-- *$`P \boxtimes_I -` commutes with the differential of morphisms, for a bounded bimodule.* Over a
ring of characteristic two, if the operations $`\delta^1_{k+1}` of {lean}`P` vanish for $`k \ge K`,
then for every morphism {lean}`F` from {lean}`N` to {lean}`N'` the differential of
$`P \boxtimes_I F` is $`P \boxtimes_I \partial F`.
-/
theorem morphismDifferential_boxTensorMorphism_of_coeff_eq_zero
    (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {K : ℕ}
    (hPK : ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' A}
    (hF : F ∈ TypeDStructure.morphisms N N') :
    TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N' hP hιA hdB hN') (P.boxTensorMorphism idemA N N' F) =
      P.boxTensorMorphism idemA N N' (TypeDStructure.morphismDifferential N N' F) :=
  morphismDifferential_boxTensorMorphism_of_eq hP hιA hdB hN hN' hF
    (P.morphismDifferential_boxMorphism_of_coeff_eq_zero N N' hdB hN hN' hPK F)

/-- *$`P \boxtimes_I -` commutes with the differential of morphisms, for bounded type $`D`
structures.* Over a ring of characteristic two, if heights on the generators of {lean}`N` and of
{lean}`N'` strictly increase along their nonzero coefficients, then for every morphism {lean}`F`
from {lean}`N` to {lean}`N'` the differential of $`P \boxtimes_I F` is $`P \boxtimes_I \partial F`.
-/
theorem morphismDifferential_boxTensorMorphism_of_lt (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hN' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (h' : X' → ℕ)
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) {F : Matrix X X' A}
    (hF : F ∈ TypeDStructure.morphisms N N') :
    TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N' hP hιA hdB hN') (P.boxTensorMorphism idemA N N' F) =
      P.boxTensorMorphism idemA N N' (TypeDStructure.morphismDifferential N N' F) :=
  morphismDifferential_boxTensorMorphism_of_eq hP hιA hdB hN hN' hF
    (P.morphismDifferential_boxMorphism_of_lt N N' hdB hN hN' h hh h' hh' F)

/-! ### Homotopy invariance -/

/-- The core of the homotopy invariance theorems: the relations
$`\partial(P \boxtimes (F, G)) = (P \boxtimes F) \cdot (P \boxtimes G) + P \boxtimes (F \cdot G)`
and $`\partial(P \boxtimes H) = P \boxtimes (F \cdot G) + P \boxtimes id` add up, in characteristic
two, to
$`(P \boxtimes F) \cdot (P \boxtimes G) + P \boxtimes id = \partial(P \boxtimes (F, G) + P \boxtimes H)`,
which restricts to the generators with matching idempotents. -/
private theorem boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_eq [DecidableEq Y]
    (hPu : P.IsStrictlyUnital ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' A}
    {G : Matrix X' X A} {H : Matrix X X A} (hF : F ∈ TypeDStructure.morphisms N N')
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (h₁ : TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N hdB hN)
        (P.boxCompHomotopy N N' N F G) =
      P.boxMorphism N N' F * P.boxMorphism N' N G + P.boxMorphism N N (F * G))
    (h₂ : TypeDStructure.morphismDifferential (P.boxTypeD N hdB hN) (P.boxTypeD N hdB hN)
        (P.boxMorphism N N H) = P.boxMorphism N N (F * G) + P.boxMorphism N N N.idMorphism) :
    P.boxTensorMorphism idemA N N' F * P.boxTensorMorphism idemA N' N G +
        (P.boxTensorTypeD N hP hιA hdB hN).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N hP hιA hdB hN)
        ((P.boxCompHomotopy N N' N F G).submatrix Subtype.val Subtype.val +
          P.boxTensorMorphism idemA N N H) := by
  -- The homotopy does not lead to generators with mismatched idempotents.
  have hvan (p : Y × X) (q : Y × X) (hq : ¬idemA q.1 = N.idem q.2) :
      (P.boxCompHomotopy N N' N F G + P.boxMorphism N N H) p q = 0 := by
    rw [Matrix.add_apply, boxCompHomotopy_eq_zero_of_isRightIdemCompatible hP hιA N hF hG hG' p hq,
      boxMorphism_eq_zero_of_isRightIdemCompatible hP hιA N hH p hq, add_zero]
  have hsub : (P.boxCompHomotopy N N' N F G).submatrix Subtype.val Subtype.val +
      P.boxTensorMorphism idemA N N H =
        (P.boxCompHomotopy N N' N F G + P.boxMorphism N N H).submatrix Subtype.val Subtype.val := by
    simp only [boxTensorMorphism, Matrix.submatrix_add, Pi.add_apply]
  -- In characteristic two the shared term `P ⊠ (F * G)` cancels.
  have hcancel (M₁ M₂ M₃ : Matrix (Y × X) (Y × X) B) : M₁ + M₂ + (M₂ + M₃) = M₁ + M₃ := by
    rw [show M₁ + M₂ + (M₂ + M₃) = M₁ + M₃ + (M₂ + M₂) by abel, add_self_eq_zero_of_charTwo R,
      add_zero]
  rw [hsub, ← hPu.boxTensorMorphism_idMorphism hP hιA hdB hN,
    boxTensorMorphism_mul_boxTensorMorphism hP hιA hF, boxTensorTypeD_eq_restrict,
    TypeDStructure.morphismDifferential_submatrix _
      (F := P.boxCompHomotopy N N' N F G + P.boxMorphism N N H) (hF := fun p q _ hq => hvan p q hq),
    map_add, h₁, h₂, hcancel]
  simp only [boxTensorMorphism, Matrix.submatrix_add, Pi.add_apply]

/-- *Homotopy invariance of the box tensor product with a bounded type $`DA` bimodule, in the type
$`D` structure.* Over a ring of characteristic two, let {lean}`P` be strictly unital and compatible
with right idempotents {lean}`idemA`, the idempotents of {lean}`A` orthogonal, and the operations
$`\delta^1_{k+1}` of {lean}`P` vanish for $`k \ge K`. Let {lean}`F` from {lean}`N` to {lean}`N'` and
{lean}`G` from {lean}`N'` to {lean}`N` be homomorphisms, and {lean}`H` a morphism with
$`\partial H = F \cdot G + id`. Then on the box tensor products over the idempotents

$`(P \boxtimes_I F) \cdot (P \boxtimes_I G) + id = \partial(P \boxtimes (F, G)|_I + P \boxtimes_I H)`,

so $`(P \boxtimes_I F) \cdot (P \boxtimes_I G)` is homotopic to the identity of $`P \boxtimes_I N`,
the homotopy being a morphism
({name}`TauCeti.TypeDAStructure.submatrix_boxCompHomotopy_mem_morphisms`,
{name}`TauCeti.TypeDAStructure.boxTensorMorphism_mem_morphisms`). Together with the same statement
for $`G \cdot F`, a homotopy equivalence from {lean}`N` to {lean}`N'` induces one from
$`P \boxtimes_I N` to $`P \boxtimes_I N'`. -/
theorem boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero [DecidableEq Y]
    (hPu : P.IsStrictlyUnital ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {K : ℕ}
    (hPK : ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' A} {G : Matrix X' X A}
    {H : Matrix X X A} (hF : F ∈ TypeDStructure.morphisms N N')
    (hF' : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (hH' : TypeDStructure.morphismDifferential N N H = F * G + N.idMorphism) :
    P.boxTensorMorphism idemA N N' F * P.boxTensorMorphism idemA N' N G +
        (P.boxTensorTypeD N hP hιA hdB hN).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N hP hιA hdB hN)
        ((P.boxCompHomotopy N N' N F G).submatrix Subtype.val Subtype.val +
          P.boxTensorMorphism idemA N N H) :=
  boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_eq hPu hP hιA hdB hN hF hG hG' hH
    (P.morphismDifferential_boxCompHomotopy_of_coeff_eq_zero N N' N hdB hPK hF' hG')
    (P.morphismDifferential_boxMorphism_eq_add_of_coeff_eq_zero N N hdB hN hN hPK hH')

/-- *Homotopy invariance of the box tensor product of bounded type $`D` structures with a type $`DA`
bimodule, in the type $`D` structure.* Over a ring of characteristic two, let {lean}`P` be strictly
unital and compatible with right idempotents {lean}`idemA`, the idempotents of {lean}`A` orthogonal,
and heights on the generators of {lean}`N` and of {lean}`N'` strictly increase along their nonzero
coefficients. Let {lean}`F` from {lean}`N` to {lean}`N'` and {lean}`G` from {lean}`N'` to {lean}`N`
be homomorphisms, and {lean}`H` a morphism with $`\partial H = F \cdot G + id`. Then on the box
tensor products over the idempotents

$`(P \boxtimes_I F) \cdot (P \boxtimes_I G) + id = \partial(P \boxtimes (F, G)|_I + P \boxtimes_I H)`,

whatever the operations of {lean}`P`; see
{name}`TypeDAStructure.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero`. -/
theorem boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_lt [DecidableEq Y]
    (hPu : P.IsStrictlyUnital ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (h' : X' → ℕ)
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) {F : Matrix X X' A} {G : Matrix X' X A}
    {H : Matrix X X A} (hF : F ∈ TypeDStructure.morphisms N N')
    (hF' : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (hH' : TypeDStructure.morphismDifferential N N H = F * G + N.idMorphism) :
    P.boxTensorMorphism idemA N N' F * P.boxTensorMorphism idemA N' N G +
        (P.boxTensorTypeD N hP hιA hdB hN).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeD N hP hιA hdB hN)
        (P.boxTensorTypeD N hP hιA hdB hN)
        ((P.boxCompHomotopy N N' N F G).submatrix Subtype.val Subtype.val +
          P.boxTensorMorphism idemA N N H) :=
  boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_eq hPu hP hιA hdB hN hF hG hG' hH
    (P.morphismDifferential_boxCompHomotopy_of_lt N N' N hdB h hh h' hh' h hh hF' hG')
    (P.morphismDifferential_boxMorphism_eq_add_of_lt N N hdB hN hN h hh h hh hH')

end BoxTensor

end TypeDAStructure

end TauCeti
