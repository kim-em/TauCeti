/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Field.ProperSpace
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the archimedean unitary group of a definite form

Let $`E` be a CM field with infinite adeles $`E_{\infty}` and finite adeles $`\mathbb{A}_f`, let
$`s` be a sign vector, and let $`G(s) = G_{\infty}(s) \times G_f` be the adelic unitary group, where
$`G_{\infty}(s) = U(\operatorname{diag}(s))(E_{\infty})` and $`G_f = U(1_n)(\mathbb{A}_f)`.

* For definite signs, all equal to a common sign $`\varepsilon = \pm1`, the form
  $`\operatorname{diag}(s) = \varepsilon \cdot 1_n` has the same unitary group as $`1_n`, and
  $`G_{\infty}(s) = U(n)(E_{\infty})` is compact: the entries of a unitary matrix have absolute
  value at most one at every infinite place.
* Whenever $`G_{\infty}(s)` is compact, the projection $`G(s) \to G_f` is a proper map, so in
  particular compact subsets of $`G_f` have compact preimages in $`G(s)`.

## Main results

* {forward}`TauCeti.norm_apply_le_one_of_star_mul_self_eq_one`: the entries of a unitary matrix over
  the infinite adeles have norm at most one at every infinite place.
* {forward}`TauCeti.isCompact_infiniteAdelicUnitaryGroup_of_forall_eq`: $`G_{\infty}(s)` is compact
  for definite signs, so that it is a compact space for the signs $`(1, \ldots, 1)`.
* {forward}`TauCeti.adelicUnitaryGroup.isProperMap_finitePart`: if $`G_{\infty}(s)` is compact, the
  projection $`G(s) \to G_f` is proper.

## References

* V. Platonov and A. Rapinchuk, _Algebraic Groups and Number Theory_, Academic Press (1994),
  Chapter 5.
-/

public section
noncomputable section

open Matrix NumberField Topology
open scoped NumberField.AdeleRing

namespace TauCeti

/-! ### The archimedean unitary group of a definite form is compact -/

section Compact

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- *The entries of a unitary matrix over the infinite adeles have norm at most one.* If
{lean}`M* M = 1` for a square matrix {lean}`M` over the infinite adeles of a CM field, then every
entry of {lean}`M` has norm at most one at every infinite place {lean}`w`: read in $`\mathbb{C}`
through the embedding attached to {lean}`w`, which turns conjugation into complex conjugation,
{lean}`M` becomes a unitary complex matrix ({name}`entry_norm_bound_of_unitary`). -/
theorem norm_apply_le_one_of_star_mul_self_eq_one {M : Matrix ι ι (InfiniteAdeleRing E)}
    (hM : star M * M = 1) (i j : ι) (w : InfinitePlace E) : ‖M i j w‖ ≤ 1 := by
  have hU : M.map (infiniteAdeleToComplex E w) ∈ unitaryGroup ι ℂ :=
    map_mem_unitary _ (infiniteAdeleToComplex_star w ·) (mem_unitaryGroup_iff'.2 hM)
  calc ‖M i j w‖ = ‖M.map (infiniteAdeleToComplex E w) i j‖ := by
        rw [map_apply, infiniteAdeleToComplex_apply,
          (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            (map_zero _)]
    _ ≤ 1 := entry_norm_bound_of_unitary hU i j

variable (E) in
/-- *The archimedean unitary group of a definite form is compact*: if all the signs $`s(i)` are
equal to a common sign {lean}`ε`, then $`\operatorname{diag}(s) = \varepsilon \cdot 1_n`, so
$`G_{\infty}(s) = U(n)(E_{\infty})` is a closed subset of the matrices over the infinite adeles
whose entries have norm at most one at every infinite place
({name}`norm_apply_le_one_of_star_mul_self_eq_one`). -/
theorem isCompact_infiniteAdelicUnitaryGroup_of_forall_eq {s : ι → ℤˣ} (ε : ℤˣ)
    (hs : ∀ i, s i = ε) :
    IsCompact (infiniteAdelicUnitaryGroup E s : Set (GL ι (InfiniteAdeleRing E))) := by
  have hball (w : InfinitePlace E) : IsCompact (Metric.closedBall (0 : w.Completion) 1) :=
    haveI := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
    isCompact_closedBall 0 1
  have hd : (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) =
      ((ε : ℤ) : InfiniteAdeleRing E) • (1 : Matrix ι ι (InfiniteAdeleRing E)) := by
    rw [smul_one_eq_diagonal]
    simp only [hs]
  have he := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_diagonal_intCast_units (R := InfiniteAdeleRing E) s)
  have hB : IsCompact (Set.matrix (m := ι) (n := ι) (Set.univ.pi fun w : InfinitePlace E ↦
      Metric.closedBall (0 : w.Completion) 1 : Set (InfiniteAdeleRing E))) :=
    (isCompact_univ_pi hball).matrix
  refine isCompact_iff_compactSpace.2 (isCompact_univ_iff.1 ?_)
  convert he.isCompact_preimage hB using 1
  refine (Set.eq_univ_of_forall fun g ↦ ?_).symm
  -- As `ε` is a unit, `g* (ε • 1) g = ε • 1` gives `g* g = 1`.
  have hg : star ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) *
      ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) = 1 := by
    have h := mem_unitaryGroupOf_iff.1 g.property
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
    exact ((ε.isUnit.map (Int.castRingHom (InfiniteAdeleRing E))).smul_left_cancel).1 h
  rw [Set.mem_preimage, Set.mem_matrix]
  intro i j w _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_apply_le_one_of_star_mul_self_eq_one hg i j w

/-- For the signs $`(1, \ldots, 1)`, $`G_{\infty}(1) = U(n)(E_{\infty})` is a compact space. -/
instance : CompactSpace (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) :=
  isCompact_iff_compactSpace.mp
    (isCompact_infiniteAdelicUnitaryGroup_of_forall_eq E 1 fun _ ↦ rfl)

end Compact

/-! ### The projection to the finite part is proper -/

section Proper

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- *If $`G_{\infty}(s)` is compact, the projection $`G(s) \to G_f` is proper*: through the
homeomorphism $`G(s) \simeq_{t} G_{\infty}(s) \times G_f` it is the second projection, which is
proper as the first factor is compact. In particular compact subsets of $`G_f` have compact
preimages in $`G(s)`. -/
theorem adelicUnitaryGroup.isProperMap_finitePart (s : ι → ℤˣ)
    [CompactSpace (infiniteAdelicUnitaryGroup E s)] :
    IsProperMap (adelicUnitaryGroup.finitePart E s) := by
  let e := Homeomorph.Set.prod (infiniteAdelicUnitaryGroup E s : Set (GL ι (InfiniteAdeleRing E)))
    (finiteAdelicUnitaryGroup E ι : Set (GL ι 𝔸ᶠ[E]))
  have he : ⇑(adelicUnitaryGroup.finitePart E s) = Prod.snd ∘ e :=
    funext fun g ↦ Subtype.ext (adelicUnitaryGroup.coe_finitePart g)
  have : CompactSpace (infiniteAdelicUnitaryGroup E s : Set (GL ι (InfiniteAdeleRing E))) :=
    inferInstanceAs (CompactSpace (infiniteAdelicUnitaryGroup E s))
  rw [he]
  exact isProperMap_snd_of_compactSpace.comp e.isProperMap

/-- $`G(s) \simeq_{t} G_{\infty}(s) \times G_f` is locally compact. -/
instance adelicUnitaryGroup.locallyCompactSpace {s : ι → ℤˣ} :
    LocallyCompactSpace (adelicUnitaryGroup E s) :=
  (adelicUnitaryGroup.prodEquiv E s).toHomeomorph.locallyCompactSpace_iff.2 inferInstance

end Proper

end TauCeti
