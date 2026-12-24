/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Unitary.Sphere.Bundle
public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.Submersion
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.AlgebraicTopology.Singular.SpecialUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The height function of $`S^{2n+1}` pulled back to $`\operatorname{SU}(1 + n)`

For $`n \ge 1` the evaluation map $`\pi : \operatorname{SU}(1 + n) \to S^{2n+1}`,
$`A \mapsto A e_0`, on the first coordinate vector $`e_0` of $`\mathbb{C}^{1 + n}`, is a smooth
fibre bundle with fibre $`\operatorname{SU}(n)`
({name}`TauCeti.contMDiffFiberBundle_specialUnitarySphereAtlas`). For a unit vector $`v` of
$`\mathbb{C}^{1 + n}` consider the height function
$`h_v(x) = \langle x, v\rangle_{\mathbb{R}} = \operatorname{Re} \langle v, x\rangle` of the sphere
and its pullback

$`f_v(A) = h_v(A e_0) = \operatorname{Re} \langle v, A e_0\rangle`
({forward_lean}`TauCeti.specialUnitaryHeight v`)

to $`\operatorname{SU}(1 + n)`. The height $`h_v` is a Morse function with the two poles $`\pm v` as
its critical points, of Morse indices $`2n + 1` at $`v` and $`0` at $`-v`. Since $`\pi` is a
submersion ({name}`TauCeti.isRegularPoint_specialUnitarySphereMap`) whose fibres are connected,
being translates of $`\operatorname{SU}(n)`, the pullback $`f_v` is a Morse–Bott function
({forward}`TauCeti.isMorseBottFamily_specialUnitaryHeight`). Its critical set is
$`\pi^{-1}\{v, -v\}`, the two fibres over the poles, each a copy of $`\operatorname{SU}(n)`
({forward}`TauCeti.criticalPoints_specialUnitaryHeight`), and its Morse index is $`2n + 1` along the
fibre over $`v` and $`0` along the fibre over $`-v`
({forward}`TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_self`,
{forward}`TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_neg`).

For $`n = 2` this is the Morse–Bott function on $`\operatorname{SU}(3)` pulled back from $`S^5`
along $`\operatorname{SU}(2) \to \operatorname{SU}(3) \to S^5`: its two critical manifolds are
copies of $`\operatorname{SU}(2) \cong S^3`, of indices $`0` and $`5`. Index plus dimension of the
fibre over $`v` is $`5 + 3 = 8 = \dim \operatorname{SU}(3)`, so its coindex is $`0`. This Morse–Bott
function is perfect: each copy of $`S^3` contributes $`1 + t^3`, shifted by its index, so its
Morse–Bott count is $`(1 + t^3) + t^5 (1 + t^3)`, which is the Poincaré polynomial of
$`\operatorname{SU}(3)` ({forward}`TauCeti.morseBottCount_specialUnitaryHeight`). Here the Betti
numbers of $`\operatorname{SU}(3)` come from the Serre filtration of the same bundle
({name}`TauCeti.bettiNumber_specialUnitaryGroup_three`).

## Main definitions

* {forward_lean}`TauCeti.specialUnitaryHeight v`: the function
  $`A \mapsto \operatorname{Re} \langle v, A e_0\rangle` on $`\operatorname{SU}(1 + n)`.
* {forward}`TauCeti.specialUnitarySphereMapFiberChartedSpace` $`c`: the regular-fibre atlas on the
  fibre of $`A \mapsto A e_0` over $`c`, a local instance in this file.

## Main results

* {forward}`TauCeti.criticalPoints_specialUnitaryHeight`: its critical set is $`\pi^{-1}\{v, -v\}`.
* {forward}`TauCeti.isMorseBottFamily_specialUnitaryHeight`: it is a Morse–Bott function, with the
  fibres of $`\pi` over the poles $`\pm v` as its critical submanifolds.
* {forward}`TauCeti.manifoldMorseIndex_specialUnitaryHeight`: along the fibres over $`\pm v` its
  Morse index at $`A` is that of the height function at $`A e_0`.
* {forward}`TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_self`,
  {forward}`TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_neg`: its Morse index is $`2n + 1`
  along the fibre over $`v` and $`0` along the fibre over $`-v`.
* {forward}`TauCeti.index_isMorseBottFamily_specialUnitaryHeight`: the same indices, as the indices
  of the pieces of the Morse–Bott family.
* {forward}`TauCeti.morseBottCount_specialUnitaryHeight`: for $`n = 2` its Morse–Bott count is the
  sequence of Betti numbers of $`\operatorname{SU}(3)`, so it is a perfect Morse–Bott function.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.2 (the fibre bundles
  $`\operatorname{SU}(n) \to \operatorname{SU}(n + 1) \to S^{2n+1}`).
-/

public section

noncomputable section

open Matrix Metric Set
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {n : ℕ}

/-- The *height function pulled back to $`\operatorname{SU}(1 + n)`*:
$`A \mapsto \langle A e_0, v\rangle_{\mathbb{R}} = \operatorname{Re} \langle v, A e_0\rangle`, the
height function {lean}`TauCeti.sphereHeight v` of the unit sphere of $`\mathbb{C}^{1 + n}` composed
with the evaluation map $`A \mapsto A e_0` ({name}`TauCeti.specialUnitarySphereMap`). -/
def specialUnitaryHeight (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :
    specialUnitaryGroup (Fin (1 + n)) ℂ → ℝ :=
  sphereHeight v ∘ specialUnitarySphereMap n

theorem specialUnitaryHeight_def (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :
    specialUnitaryHeight v = sphereHeight v ∘ specialUnitarySphereMap n :=
  (rfl)

@[simp]
theorem specialUnitaryHeight_apply (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1)
    (A : specialUnitaryGroup (Fin (1 + n)) ℂ) :
    specialUnitaryHeight v A = ⟪(specialUnitarySphereMap n A : EuclideanSpace ℂ (Fin (1 + n))),
      (v : EuclideanSpace ℂ (Fin (1 + n)))⟫_ℝ :=
  sphereHeight_apply v _

/-- The pullback height function is smooth. -/
theorem contMDiff_specialUnitaryHeight (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :
    ContMDiff (specialUnitaryGroup.model (Fin (1 + n)) ℂ) 𝓘(ℝ) ∞ (specialUnitaryHeight v) :=
  (isMorse_sphereHeight v).contMDiff.comp contMDiff_specialUnitarySphereMap

section Pullback

variable [NeZero n] (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1)

/-- The *regular-fibre atlas of a fibre of $`A \mapsto A e_0`*: the atlas
{name}`TauCeti.regularFiberChartedSpace` on the fibre of {name}`TauCeti.specialUnitarySphereMap`
$`n` over a point {lean}`c` of $`S^{2n+1}`, which is a regular value. -/
abbrev specialUnitarySphereMapFiberChartedSpace
    (c : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :=
  regularFiberChartedSpace (by simp) contMDiff_specialUnitarySphereMap
    BoundarylessManifold.isInteriorPoint (isRegularValue_specialUnitarySphereMap c)

attribute [local instance] specialUnitarySphereMapFiberChartedSpace

/-- *The critical set of the pullback height function* is $`\pi^{-1}\{v, -v\}`, the union of the
fibres of $`A \mapsto A e_0` over the two poles. -/
@[simp]
theorem criticalPoints_specialUnitaryHeight :
    criticalPoints (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) =
      specialUnitarySphereMap n ⁻¹' {v, -v} := by
  ext A
  rw [specialUnitaryHeight_def,
    (isRegularPoint_specialUnitarySphereMap A).mem_criticalPoints_comp_iff
      (contMDiff_specialUnitarySphereMap.mdifferentiableAt (by simp))
      ((isMorse_sphereHeight v).contMDiff.mdifferentiableAt (by simp)), criticalPoints_sphereHeight]
  rfl

/-- *The pullback height function is Morse–Bott.* The fibres of $`A \mapsto A e_0` over the two
critical points $`\pm v` of the height function, with their regular-fibre atlases
{name}`TauCeti.specialUnitarySphereMapFiberChartedSpace`, exhibit
{lean}`TauCeti.specialUnitaryHeight v` as a Morse–Bott function on $`\operatorname{SU}(1 + n)`. Each
fibre is a copy of $`\operatorname{SU}(n)`; for $`n = 2` these are the two critical copies of
$`\operatorname{SU}(2) \cong S^3` in $`\operatorname{SU}(3)`. -/
theorem isMorseBottFamily_specialUnitaryHeight :
    IsMorseBottFamily (fun p : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v) ↦
      SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_coe_regularFiber (by simp)
        contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
        (isRegularValue_specialUnitarySphereMap p.val)))
      (specialUnitaryHeight v) :=
  (isMorse_sphereHeight v).isMorseBottFamily_comp contMDiff_specialUnitarySphereMap
    isRegularPoint_specialUnitarySphereMap fun p _ ↦
      (isPathConnected_specialUnitarySphereMap_preimage_singleton' p).isConnected

/-- *The index along a critical fibre.* At every $`A \in \operatorname{SU}(1 + n)` with
$`A e_0 = \pm v`, the Morse index of the pullback height function is the Morse index of the height
function of the sphere at $`A e_0`. -/
theorem manifoldMorseIndex_specialUnitaryHeight {A : specialUnitaryGroup (Fin (1 + n)) ℂ}
    (hA : specialUnitarySphereMap n A ∈ ({v, -v} : Set _)) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) A =
      manifoldMorseIndex (𝓡 (2 * n + 1)) (sphereHeight v) (specialUnitarySphereMap n A) :=
  (isRegularPoint_specialUnitarySphereMap A).manifoldMorseIndex_comp
    ((isMorse_sphereHeight v).contMDiff.of_le (by simp) _)
    (contMDiff_specialUnitarySphereMap.of_le (by simp) _) (by rwa [criticalPoints_sphereHeight])

/-- *The fibre over {lean}`v` has index $`2n + 1`.* At every $`A \in \operatorname{SU}(1 + n)` with
$`A e_0 = v`, the Morse index of the pullback height function is $`2n + 1`: the fibre over {lean}`v`
is its maximum. -/
theorem manifoldMorseIndex_specialUnitaryHeight_of_eq_self
    {A : specialUnitaryGroup (Fin (1 + n)) ℂ} (hA : specialUnitarySphereMap n A = v) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) A =
      2 * n + 1 := by
  rw [manifoldMorseIndex_specialUnitaryHeight v (by simp [hA]), hA,
    manifoldMorseIndex_sphereHeight_self]

/-- *The fibre over $`-v` has index $`0`.* At every $`A \in \operatorname{SU}(1 + n)` with
$`A e_0 = -v`, the Morse index of the pullback height function is $`0`: the fibre over $`-v` is its
minimum. -/
theorem manifoldMorseIndex_specialUnitaryHeight_of_eq_neg
    {A : specialUnitaryGroup (Fin (1 + n)) ℂ} (hA : specialUnitarySphereMap n A = -v) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) A =
      0 := by
  rw [manifoldMorseIndex_specialUnitaryHeight v (by simp [hA]), hA,
    manifoldMorseIndex_sphereHeight_neg]

/-- *The indices of the two critical fibres.* As a piece of the Morse–Bott family
{name}`TauCeti.isMorseBottFamily_specialUnitaryHeight`, the fibre over the pole {lean}`v` has index
$`2n + 1` and the fibre over $`-v` has index $`0`. -/
theorem index_isMorseBottFamily_specialUnitaryHeight
    (a : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v)) :
    (isMorseBottFamily_specialUnitaryHeight v).index a = if a.val = v then 2 * n + 1 else 0 := by
  refine ((isMorse_sphereHeight v).index_isMorseBottFamily_comp contMDiff_specialUnitarySphereMap
    isRegularPoint_specialUnitarySphereMap
    (fun p _ ↦ (isPathConnected_specialUnitarySphereMap_preimage_singleton' p).isConnected)
    a).trans ?_
  split_ifs with hv
  · rw [hv, manifoldMorseIndex_sphereHeight_self]
  · rw [(mem_criticalPoints_sphereHeight_iff.1 a.property).resolve_left hv,
      manifoldMorseIndex_sphereHeight_neg]

end Pullback

/-! ### $`\operatorname{SU}(3)`: a perfect Morse–Bott function -/

section SpecialUnitaryThree

attribute [local instance] specialUnitarySphereMapFiberChartedSpace

variable (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1) (k : Type) [Ring k]
  [StrongRankCondition k]

/-- *The Morse–Bott function on $`\operatorname{SU}(3)` is perfect.* Over a ring with the strong
rank condition, the Morse–Bott count $`\sum_a b_{j - \lambda_a}(S_a; k)` of the height function of
$`S^5` pulled back to $`\operatorname{SU}(3)` is the {lean}`j`-th Betti number of
$`\operatorname{SU}(3)`. Its two critical manifolds are copies of $`\operatorname{SU}(2) \cong S^3`,
of indices $`0` and $`5`, so the count is $`1` in the degrees $`0`, $`3` (the fibre over $`-v`) and
$`5`, $`8` (the fibre over {lean}`v`) and $`0` otherwise: $`(1 + t^3) + t^5 (1 + t^3)`, the Poincaré
polynomial of $`\operatorname{SU}(3)`. -/
theorem morseBottCount_specialUnitaryHeight (j : ℕ) :
    (isMorseBottFamily_specialUnitaryHeight v).morseBottCount k j =
      bettiNumber k (specialUnitaryGroup (Fin 3) ℂ) j := by
  -- The pieces are indexed by the two poles.
  let e := boolEquivCriticalPointsSphereHeight (n := 2 * 2 + 1) v
  have : Fintype (criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v)) := .ofEquiv _ e
  rw [(isMorseBottFamily_specialUnitaryHeight v).morseBottCount_eq_sum, Finset.sum_filter,
    ← e.sum_comp, Fintype.sum_bool]
  simp only [e, coe_boolEquivCriticalPointsSphereHeight_true,
    coe_boolEquivCriticalPointsSphereHeight_false, ite_true,
    index_isMorseBottFamily_specialUnitaryHeight, bettiNumber_specialUnitarySphereMap_fiber,
    bettiNumber_specialUnitaryGroup_two, (ne_neg_of_mem_unit_sphere ℝ v).symm, ite_false,
    bettiNumber_specialUnitaryGroup_three]
  norm_cast
  split_ifs <;> omega

end SpecialUnitaryThree

end TauCeti
