/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.AlmostComplex.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Covector
import scripts.DocRoles

set_option doc.verso true

/-!
# Interpolating almost complex structures of contact type

Let $`M` be a completion of a Liouville domain $`W \subseteq M` for the form $`\omega` with
primitive $`\alpha`, let $`Z` be its Liouville field, and let
$`r = \operatorname{liouvilleRadialCoordinate}(Z, W)` be the radial coordinate of the cylindrical
end. An almost complex structure $`J` is of *contact type* on $`\{r > R\}` when
$`dr \circ J = -\alpha` there. Floer strips and cylinders, and the continuation strips and cylinders
between them, stay in $`\{r \le R\}` when their almost complex structures are of contact type and
tame on $`\{r > R\}`, at every point of the domain
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.NoEscape")}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`,
{name (scope := "TauCeti.Geometry.Symplectic.Liouville.FloerNoEscape")}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`).
This file shows that the interpolations by which continuation data are built keep this condition.

At a point $`x` of the end, a structure $`J` is of contact type exactly when
$`dr_x \circ J_x = dr_x \circ J_0 x` for one $`J_0` of contact type. Relative to a compatible
$`J_0`, this is the linear condition $`dr_x \circ C = 0` on the Cayley coordinate $`C` of $`J`
({name}`TauCeti.AlmostComplexStructure.comp_cayley_eq_zero_iff`), which survives the Cayley segments
and contractions ({module}`TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Covector`).
Hence:

* *Continuation homotopies.* If the end families $`J_1 t` and $`J_2 t` and the base structure $`J_0`
  are of contact type on $`\{r > R\}`, so is the continuation homotopy
  {name}`TauCeti.SmoothTwoForm.Compatible.continuationAlmostComplex` at every $`(s, t)`
  ({forward}`TauCeti.SmoothTwoForm.Compatible.mvfderiv_continuationAlmostComplex_apply_eq_neg`). It
  therefore satisfies the contact-type hypothesis of the no-escape theorems uniformly in the
  domain, and equals the prescribed end structures for $`s \le 0` and $`s \ge 1`.
* *Contractibility.* On a σ-compact completion and for $`R > 1`, the smooth $`\omega`-compatible
  structures of contact type on $`\{r > R\}` form a contractible space, for the $`C^{\infty}`
  topology of any covering frame system of $`\operatorname{End}(TM)` (in the namespace
  {name}`TauCeti.IsLiouvilleCompletion`,
  {forward (full := TauCeti.IsLiouvilleCompletion.contractibleSpace_compatible_mvfderiv_apply_eq_neg_frameTopology)}`contractibleSpace_compatible_mvfderiv_apply_eq_neg_frameTopology`).
  It is nonempty by {name}`TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg`,
  and the Cayley contraction onto any of its members stays in it.

## Main results

* {forward}`TauCeti.SmoothTwoForm.Compatible.mvfderiv_continuationAlmostComplex_apply_eq_neg`: the
  continuation homotopy between structures of contact type, based at a structure of contact type,
  is of contact type.
* {forward}`TauCeti.IsLiouvilleCompletion.contractibleSpace_compatible_mvfderiv_apply_eq_neg_frameTopology`:
  the compatible structures of contact type on $`\{r > R\}` form a contractible space.

## References

* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Section 3 (almost complex structures of contact type on Liouville completions).
* M. Abouzaid and P. Seidel, _An open string analogue of Viterbo functoriality_, Geom. Topol.
  *14* (2010), 627--718; arXiv:0712.3177v2, Section 7.
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Proposition 2.5.13 (the Cayley chart on tame and compatible complex
  structures).
-/

public section

open Bundle
open scoped Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x} {R : ℝ}

namespace SmoothTwoForm.Compatible

variable {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {J₁ J₂ : ℝ → SmoothAlmostComplexStructure I M}

/-- *Continuation homotopies of structures of contact type are of contact type.* Let {lean}`J₀` be
{lean}`σ`-compatible and $`J_1 t`, $`J_2 t` be {lean}`σ`-tame. If {lean}`J₀` and every $`J_1 t` and
$`J_2 t` are of contact type on $`\{r > R\}`, that is $`dr \circ J = -\alpha` there, then so is the
continuation homotopy at every $`z = (s, t)`. -/
theorem mvfderiv_continuationAlmostComplex_apply_eq_neg (h₀ : σ.Compatible J₀)
    (hJ₁ : ∀ t, σ.Tames (J₁ t)) (hJ₂ : ∀ t, σ.Tames (J₂ t))
    (h₀c : ∀ x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J₀ x v) = -α.val x ![v])
    (h₁c : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J₁ t x v) = -α.val x ![v])
    (h₂c : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J₂ t x v) = -α.val x ![v])
    (z : ℝ × ℝ) (x : M) (hx : R < liouvilleRadialCoordinate Z W x) (v : TangentSpace I x) :
    mvfderiv I (liouvilleRadialCoordinate Z W) x
        (h₀.continuationAlmostComplex J₁ J₂ hJ₁ hJ₂ z x v) = -α.val x ![v] := by
  rw [h₀.eq_cayleySegment_of_cayley_eq (hJ₁ z.2) (hJ₂ z.2)
    (h₀.tames_continuationAlmostComplex J₁ J₂ hJ₁ hJ₂ z)
    (h₀.cayley_continuationAlmostComplex J₁ J₂ hJ₁ hJ₂ z), ← h₀c x hx v]
  exact h₀.apply_cayleySegment_apply (hJ₁ z.2) (hJ₂ z.2)
    (a := (mvfderiv I (liouvilleRadialCoordinate Z W) x : TangentSpace I x →ₗ[ℝ] ℝ))
    (fun w ↦ by simp [h₁c z.2 x hx, h₀c x hx]) (fun w ↦ by simp [h₂c z.2 x hx, h₀c x hx]) z.1 v

end SmoothTwoForm.Compatible

namespace IsLiouvilleCompletion

variable [I.Boundaryless] [T2Space M] {ω : SmoothTwoForm I M} {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → TopologicalSpace.Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- *The compatible structures of contact type form a contractible space.* On a σ-compact completion
of a Liouville domain and for $`R > 1`, the smooth {lean}`ω`-compatible almost complex structures of
contact type on $`\{r > R\}`, that is with $`dr \circ J = -\alpha` there, form a contractible space,
for the $`C^{\infty}` topology of any covering frame system of $`\operatorname{End}(TM)`. -/
theorem contractibleSpace_compatible_mvfderiv_apply_eq_neg_frameTopology [SigmaCompactSpace M]
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R)
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    ContractibleSpace {J : SmoothAlmostComplexStructure I M // ω.Compatible J ∧
      ∀ x, R < liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v]} := by
  intro _
  obtain ⟨J₀, h₀, h₀c⟩ := h.exists_compatible_mvfderiv_apply_eq_neg hZ hR
  let dr (x : M) : TangentSpace I x →ₗ[ℝ] ℝ := mvfderiv I (liouvilleRadialCoordinate Z W) x
  have := SmoothAlmostComplexStructure.contractibleSpace_compatible_and_apply_eq_frameTopology e U
    hU h.isNondegenerate hcover h₀ {x | R < liouvilleRadialCoordinate Z W x} dr
  -- Relative to `J₀`, being of contact type is agreeing with `J₀` after `dr`.
  refine (Homeomorph.subtype (q := fun J : SmoothAlmostComplexStructure I M ↦ ω.Compatible J ∧
      ∀ x ∈ {x | R < liouvilleRadialCoordinate Z W x}, ∀ v, dr x (J x v) = dr x (J₀ x v))
    (.refl _) fun J ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun hx ↦
      forall_congr' fun v ↦ ?_).contractibleSpace
  simp [dr, h₀c x hx]

end IsLiouvilleCompletion

end TauCeti
