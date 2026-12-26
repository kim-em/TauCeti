/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.EvalMulLeft
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.Topology.ContinuousMap.UltrametricStoneWeierstrass
import TauCeti.Algebra.DirectSum.Supported
import scripts.DocRoles

set_option doc.verso true

/-!
# Multipliers of dual Weyl modules evaluated along a family of matrices

Let $`\Phi` be a set of places,
$`z : C(X, \Phi \to \operatorname{Matrix}(\operatorname{Fin}(N), \operatorname{Fin}(N), k))`
continuous and
$`y : \Phi \to \operatorname{Matrix}(\operatorname{Fin}(N), \operatorname{Fin}(n), k)` fixed.
Evaluating polynomials in the variables $`x_{\tau,a,s}` at $`z(\gamma, \tau) \cdot y(\tau)`
({name}`ContinuousMap.evalMulLeft`) sends the multi-place dual Weyl modules of the column degrees in
a set $`D` onto a submodule of $`C(X, k)`. The bideterminant expansion
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion")}`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant`
is what writes the evaluated generators as linear combinations of matrix coefficients.

If $`D` is stable under raising the degree of the first column at $`\tau`, the first-column entries
$`\gamma \mapsto (z(\gamma, \tau) \cdot y(\tau))_{a,0}` are multipliers of this submodule. When the
first column of every $`y \tau` is one family $`v`, linearly independent over a subfield $`L`
containing all entries of $`z`, they determine $`z \gamma`, and the ultrametric Stone–Weierstrass
theorem for modules applies: a continuous function constant on the fibers of $`z` is in the closure
of the submodule if, on each fiber, some member equals $`1`. This holds as soon as every
$`z \gamma \tau` is invertible and some $`w` in a dual Weyl module of a degree in $`D` is a unit at
$`y`: the member is $`\gamma \mapsto w(y)^{-1} \cdot w(z(a)^{-1} \cdot z(\gamma) \cdot y)`.

## Main definitions

* {forward}`ContinuousMap.evalMulLeftSubmodule`: the image of the dual Weyl modules of the degrees
  in $`D` under {name}`ContinuousMap.evalMulLeft` of $`z` at $`y` (written z.evalMulLeft y),
  characterized by {forward}`ContinuousMap.mem_evalMulLeftSubmodule`.

## Main results

* {forward}`ContinuousMap.evalMulLeft_X_mem_leftOrder`: the first-column entries are multipliers.
* {forward}`ContinuousMap.exists_evalMulLeft_eq_one`: if every $`z a \tau` is invertible and some
  member of a dual Weyl module of a degree in $`D` is a unit at $`y`, then on the fiber of $`z`
  through $`a` some member of the submodule equals $`1`.
* {forward}`ContinuousMap.mem_topologicalClosure_evalMulLeftSubmodule`: the density criterion.
* {forward}`ContinuousMap.mem_topologicalClosure_evalMulLeftSubmodule_of_isUnit`: the density
  criterion for invertible $`z`.

## References

Adapted from the proof of [New.mem\_uniformClosure\_weylRep\_coeff][WeightCongruence-334] (the
space $`S`, the multipliers of the source and the fiber comparison of the source) in the file
Lib/GaloisRep/WeightCongruence.lean of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), with the polynomial model {name}`TauCeti.multiDualWeylModule` in
place of the semi-invariants of the source.

[WeightCongruence-334]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/WeightCongruence.lean#L334
-/

public section

open TauCeti

namespace ContinuousMap

variable {X k Φ : Type*} [TopologicalSpace X] {N n : ℕ}

section Eval

variable [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k] [DecidableEq Φ]

/-- The span of the functions $`\gamma \mapsto F(z(\gamma) \cdot y)`, for $`F` in the multi-place
dual Weyl modules of {lean}`N`-rowed matrices of the column degrees in {lean}`D`. -/
noncomputable def evalMulLeftSubmodule (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (D : Set (Φ → Fin n → ℕ)) : Submodule k C(X, k) :=
  (⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d).map (z.evalMulLeft y).toLinearMap

/-- The members of {lean}`z.evalMulLeftSubmodule y D` are the functions
$`\gamma \mapsto F(z(\gamma) \cdot y)` with $`F` in the supremum of the dual Weyl modules of the
degrees in {lean}`D`. -/
theorem mem_evalMulLeftSubmodule {z : C(X, Φ → Matrix (Fin N) (Fin N) k)}
    {y : Φ → Matrix (Fin N) (Fin n) k} {D : Set (Φ → Fin n → ℕ)} {f : C(X, k)} :
    f ∈ z.evalMulLeftSubmodule y D ↔
      ∃ F ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d, z.evalMulLeft y F = f :=
  Submodule.mem_map

/-- The function $`\gamma \mapsto F(z(\gamma) \cdot y)` lies in {lean}`z.evalMulLeftSubmodule y D`
when {lean}`F` lies in the supremum of the dual Weyl modules of the degrees in {lean}`D`. -/
theorem evalMulLeft_mem_evalMulLeftSubmodule {z : C(X, Φ → Matrix (Fin N) (Fin N) k)}
    {y : Φ → Matrix (Fin N) (Fin n) k} {D : Set (Φ → Fin n → ℕ)}
    {F : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k}
    (hF : F ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d) :
    z.evalMulLeft y F ∈ z.evalMulLeftSubmodule y D :=
  mem_evalMulLeftSubmodule.2 ⟨F, hF, rfl⟩

/-- *First-column entries are multipliers.* If raising the degree of the first column at the place
{lean}`τ` by one keeps a column degree in {lean}`D`, then for every row {lean}`a` the function
$`\gamma \mapsto (z(\gamma, \tau) \cdot y(\tau))_{a,0}` multiplies
{lean}`z.evalMulLeftSubmodule y D` into itself. -/
theorem evalMulLeft_X_mem_leftOrder [NeZero n]
    (z : C(X, Φ → Matrix (Fin N) (Fin N) k)) (y : Φ → Matrix (Fin N) (Fin n) k)
    {D : Set (Φ → Fin n → ℕ)} (τ : Φ) (hD : ∀ d ∈ D, d + Pi.single τ (Pi.single 0 1) ∈ D)
    (a : Fin N) :
    z.evalMulLeft y (MvPolynomial.X ⟨τ, a, 0⟩) ∈ (z.evalMulLeftSubmodule y D).leftOrder := by
  -- multiplying by the variable maps the module of `d` into that of `d + Pi.single τ _`
  have hX : ∀ G ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d,
      MvPolynomial.X ⟨τ, a, 0⟩ * G ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d := by
    intro G hG
    rw [← iSup_subtype''] at hG ⊢
    refine TauCeti.DirectSum.mul_mem_iSup (S := {Pi.single τ (Pi.single 0 1)})
      (fun i hi j hj ↦ ?_) ?_ hG
    · rw [Set.mem_singleton_iff.mp hi, add_comm]
      exact hD j hj
    · exact Submodule.mem_iSup_of_mem ⟨_, rfl⟩
        (DualWeylModule.X_mem_multiDualWeylModule (N := fun _ ↦ N) (n := fun _ ↦ n) τ a)
  rw [Submodule.mem_leftOrder_iff]
  intro f hf
  obtain ⟨F, hF, rfl⟩ := mem_evalMulLeftSubmodule.1 hf
  rw [← map_mul]
  exact evalMulLeft_mem_evalMulLeftSubmodule (hX F hF)

end Eval

section Unit

variable [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k] [DecidableEq Φ]

/-- *A member equal to $`1` on a fiber.* If every $`z a \tau` is invertible and {lean}`w` lies in
the dual Weyl module of a degree $`d \in D` with $`w(y)` a unit, then on the fiber of {lean}`z`
through {lean}`a` the function
$`\gamma \mapsto w(y)^{-1} \cdot w(z(a)^{-1} \cdot z(\gamma) \cdot y)` of
{lean}`z.evalMulLeftSubmodule y D` equals $`1`. -/
theorem exists_evalMulLeft_eq_one (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) {D : Set (Φ → Fin n → ℕ)}
    (a : X) (hz : ∀ τ, IsUnit (z a τ)) {d : Φ → Fin n → ℕ} (hd : d ∈ D)
    {w : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k} (hw : w ∈ multiDualWeylModule k (fun _ ↦ N) d)
    (hyw : IsUnit (MvPolynomial.eval (fun p ↦ y p.1 p.2.1 p.2.2) w)) :
    ∃ u ∈ z.evalMulLeftSubmodule y D, ∀ x, z x = z a → u x = 1 := by
  let F := Matrix.prodMvPolynomialMulLeft (fun τ ↦ (↑(hz τ).unit⁻¹ : Matrix (Fin N) (Fin N) k)) w
  have hF : F ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d :=
    Submodule.mem_iSup_of_mem d <| Submodule.mem_iSup_of_mem hd <|
      DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule _ hw
  refine ⟨(↑hyw.unit⁻¹ : k) • z.evalMulLeft y F,
    Submodule.smul_mem _ _ (evalMulLeft_mem_evalMulLeftSubmodule hF), fun x hx ↦ ?_⟩
  have hinv : (fun τ ↦ (↑(hz τ).unit⁻¹ : Matrix (Fin N) (Fin N) k) * z a τ) = fun _ ↦ 1 :=
    funext fun τ ↦ (hz τ).val_inv_mul
  -- on the fiber, `(z a)⁻¹ * z x = 1`, so `F` is carried back to `w`
  have hw' : Matrix.prodMvPolynomialMulLeft (z x) F = w := by
    rw [← AlgHom.comp_apply, ← Matrix.prodMvPolynomialMulLeft_mul, hx]
    simp only [hinv, Matrix.prodMvPolynomialMulLeft_one, AlgHom.id_apply]
  rw [smul_apply, evalMulLeft_apply, hw', smul_eq_mul, IsUnit.val_inv_mul]

end Unit

section Density

variable [CompactSpace X] [NormedField k] [IsUltrametricDist k] [DecidableEq Φ] [NeZero n]

/-- *Density criterion.* Let {lean}`k` be an ultrametric normed field, {lean}`X` compact, {lean}`L`
a subfield of {lean}`k` containing every entry of {lean}`z`, and {lean}`v` a family linearly
independent over {lean}`L` that is the first column of every $`y \tau`. Suppose {lean}`D` is stable
under raising the degree of the first column, and on every fiber of {lean}`z` some member of
{lean}`z.evalMulLeftSubmodule y D` equals $`1`. Then every continuous {lean}`φ` that is constant on
the fibers of {lean}`z` lies in the closure of {lean}`z.evalMulLeftSubmodule y D`. -/
theorem mem_topologicalClosure_evalMulLeftSubmodule (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) {D : Set (Φ → Fin n → ℕ)}
    (hD : ∀ d ∈ D, ∀ τ, d + Pi.single τ (Pi.single 0 1) ∈ D) {L : Subfield k}
    (hL : ∀ γ τ i j, z γ τ i j ∈ L) {v : Fin N → k} (hv : LinearIndependent L v)
    (hy : ∀ τ b, y τ b 0 = v b) (φ : C(X, k))
    (hφ : ∀ x a, z x = z a → φ x = φ a)
    (hone : ∀ a, ∃ u ∈ z.evalMulLeftSubmodule y D, ∀ x, z x = z a → u x = 1) :
    φ ∈ (z.evalMulLeftSubmodule y D).topologicalClosure := by
  -- the rows of `z` over `L`, indexed by a place and a row
  let zL : X → Matrix (Φ × Fin N) (Fin N) L := fun γ p b ↦ ⟨z γ p.1 p.2 b, hL γ p.1 p.2 b⟩
  refine mem_topologicalClosure_of_linearIndependent_multipliers _ zL hv
    (fun p ↦ ⟨_, evalMulLeft_X_mem_leftOrder z y p.1 (fun d hd ↦ hD d hd p.1) p.2, fun γ ↦ ?_⟩)
    φ fun a ↦ ?_
  · simp [zL, Matrix.mul_apply, hy]
  · obtain ⟨u, hu, h⟩ := hone a
    refine ⟨φ a • u, Submodule.smul_mem _ _ hu, fun x hx ↦ ?_⟩
    -- equal matrices over `L` have equal entries in `k`
    have hza : z x = z a := funext fun τ ↦ Matrix.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun hx (τ, i)) j)
    simp [hφ x a hza, h x hza]

/-- *Density criterion for invertible {lean}`z`.* The criterion
{name}`mem_topologicalClosure_evalMulLeftSubmodule` holds when every $`z \gamma \tau` is invertible
and some {lean}`w` in the dual Weyl module of a degree in {lean}`D` does not vanish at {lean}`y`:
the units on the fibers come from {name}`exists_evalMulLeft_eq_one`. -/
theorem mem_topologicalClosure_evalMulLeftSubmodule_of_isUnit
    (z : C(X, Φ → Matrix (Fin N) (Fin N) k)) (y : Φ → Matrix (Fin N) (Fin n) k)
    {D : Set (Φ → Fin n → ℕ)} (hD : ∀ d ∈ D, ∀ τ, d + Pi.single τ (Pi.single 0 1) ∈ D)
    {L : Subfield k} (hL : ∀ γ τ i j, z γ τ i j ∈ L) {v : Fin N → k} (hv : LinearIndependent L v)
    (hy : ∀ τ b, y τ b 0 = v b) (φ : C(X, k)) (hφ : ∀ x a, z x = z a → φ x = φ a)
    (hz : ∀ γ τ, IsUnit (z γ τ)) {d : Φ → Fin n → ℕ} (hd : d ∈ D)
    {w : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k} (hw : w ∈ multiDualWeylModule k (fun _ ↦ N) d)
    (hyw : MvPolynomial.eval (fun p ↦ y p.1 p.2.1 p.2.2) w ≠ 0) :
    φ ∈ (z.evalMulLeftSubmodule y D).topologicalClosure :=
  mem_topologicalClosure_evalMulLeftSubmodule z y hD hL hv hy φ hφ
    fun a ↦ exists_evalMulLeft_eq_one z y a (hz a) hd hw (Ne.isUnit hyw)

end Density

end ContinuousMap
