/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Bimodule
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Homotopy
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.Algebra.Homology.DG.Module.TensorProduct.Differential
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the basepoint of a DG local system preserves and reflects quasi-isomorphisms

For points $`a` and $`b` of a space $`B`, a DG local system at $`a`, that is a right DG module $`M`
over the chain algebra $`C_*(\Omega_a B)`, becomes one at $`b` by tensoring with the chain bimodule
$`C_*(P_{a\to b} B)` of Moore paths from $`a` to $`b`. This file shows that this ordinary tensor
product preserves quasi-isomorphisms
({forward}`TauCeti.isQuasiIso_tensorBimoduleMap_pathChainBimodule`). So basepoint change needs no
resolution of the local system: the ordinary tensor product already computes the derived one.

For preservation, when no Moore path joins $`a` to $`b`, the path chains vanish and there is nothing
to prove; reflection needs a Moore path from $`a` to $`b`, since without one $`f \otimes 1` is a map
between zero modules. Otherwise, $`C_*(P_{a\to b} B)` is a homotopy retract of the free module of
rank one as a *left* module over $`C_*(\Omega_a B)`. Fix a Moore path $`\delta` from $`a` to $`b`.
Appending its reversal, $`P_{a\to b} B \to \Omega_a B`, commutes with the loops at $`a` acting in
front, so on chains it is a map $`\rho` of left modules into $`C_*(\Omega_a B)`
({forward}`TauCeti.pathChainToLoopChain_smul`). Acting on the $`0`-chain $`[\delta]` of $`\delta`
goes back, and the composite $`c \mapsto \rho(c) \cdot [\delta]` is the push-forward of appending
$`\delta^{-1}` and then $`\delta` ({forward}`TauCeti.pathChainToLoopChain_smul_pathChainPoint`),
which the growing retracing suffix joins to the identity through a homotopy that is graded linear
for the left action ({name}`TauCeti.pathChainAppendHomotopy`). Tensoring with a right module $`M`
gives the maps $`m \otimes c \mapsto m \cdot \rho(c)` from $`M \otimes C_*(P_{a\to b} B)` to $`M`
and $`m \mapsto m \otimes [\delta]` back, and the homotopy
$`m \otimes c \mapsto (-1)^{|m|} m \otimes K(c)` between their composite and the identity. These
maps are not linear over the loops at $`b`, but they are natural in $`M`, which is all that is
needed to transfer quasi-isomorphisms
({name}`TauCeti.DGRightModuleHom.isQuasiIso_of_homotopyRetract`).

The other composite, $`m \mapsto m \cdot \rho([\delta])`, is the right action of the $`0`-chain of
the loop $`\delta \star \delta^{-1}`. That loop is joined to the unit in $`\Omega_a B`, so
$`\rho([\delta])` differs from the unit by a boundary $`d h`
({forward}`TauCeti.exists_pathChainToLoopChain_pathChainPoint_eq_one_add`), and the right action of
$`d h` is null-homotopic ({name}`TauCeti.IsDGRightModule.op_map_smul_eq_add`). So $`M` is also a
homotopy retract of $`M \otimes C_*(P_{a\to b} B)`, naturally in $`M`, and basepoint change along a
path reflects quasi-isomorphisms
({forward}`TauCeti.isQuasiIso_of_isQuasiIso_tensorBimoduleMap_pathChainBimodule`). Pushing path
chains forward along a continuous map sends the $`0`-chain of a path to that of its image
({forward}`TauCeti.cubicalChainModuleLinearMap_pathChainPoint`) and intertwines the maps $`\rho` of
a path and of its image ({forward}`TauCeti.pathChainToLoopChain_cubicalChainModuleLinearMap`).

The same two maps compare the chains on the paths from $`a` to $`b` with the chains on the loops at
$`a`: $`\alpha \mapsto \alpha \cdot [\delta]` from $`C_*(\Omega_a B)` to $`C_*(P_{a\to b} B)` is
linear for the loops at $`a` acting in front, and it is a quasi-isomorphism
({forward}`TauCeti.exists_cubicalChainDifferential_eq_and_smul_pathChainPoint_add_eq`). This is the
computation over a zero-cell in Brown's model of the chains on the based path space of a CW complex.

## Main definitions

* {forward}`TauCeti.pathChainToLoopChain`: appending the reversal of $`\delta`, on chains.
* {forward}`TauCeti.DGLocalSystem.basepointChange` applied to $`R`, $`a` and $`b`: basepoint change
  from $`a` to $`b`, the functor
  $`\mathcal{F} \mapsto \mathcal{F} \otimes_{C_*(\Omega_a B)} C_*(P_{a\to b} B)`.
* {forward}`TauCeti.tensorPathChainAct`, {forward}`TauCeti.tensorPathChainPoint`,
  {forward}`TauCeti.tensorPathChainHomotopy`: the map $`m \otimes c \mapsto m \cdot \rho(c)` from
  $`M \otimes C_*(P_{a\to b} B)` to $`M`, the map $`m \mapsto m \otimes [\delta]` back and the
  homotopy between their composite and the identity, which make $`M \otimes C_*(P_{a\to b} B)` a
  homotopy retract of $`M`.
* {forward}`TauCeti.DGLocalSystem.changeBasepoint` applied to $`R`, $`a` and $`b`: the functor
  $`M \mapsto M \otimes C_*(P_{a\to b} B)` from DG local systems at $`a` to DG local systems at
  $`b`.

## Main results

* {forward}`TauCeti.pathChainToLoopChain_smul`: $`\rho` is a map of left modules over
  $`C_*(\Omega_a B)`.
* {forward}`TauCeti.pathChainToLoopChain_smul_pathChainPoint`: $`\rho(c) \cdot [\delta]` is the
  push-forward of appending $`\delta^{-1}` and then $`\delta`.
* {forward}`TauCeti.pathChainToLoopChain_pathChainPoint`: $`\rho` sends the $`0`-chain of a path
  $`\gamma` to the $`0`-chain of the loop $`\gamma \star \delta^{-1}`.
* {forward}`TauCeti.exists_cubicalChainDifferential_eq_and_smul_pathChainPoint_add_eq`: appending
  $`\delta` is a quasi-isomorphism $`C_*(\Omega_a B) \to C_*(P_{a\to b} B)`, in the form of relative
  cycles and boundaries.
* {forward}`TauCeti.tensorPathChainPoint_tensorPathChainAct`: the composite of
  $`m \otimes c \mapsto m \cdot \rho(c)` and the map back is homotopic to the identity.
* {forward}`TauCeti.isQuasiIso_tensorBimoduleMap_pathChainBimodule`: basepoint change preserves
  quasi-isomorphisms.
* {forward}`TauCeti.exists_tensorPathChainAct_tensorPathChainPoint`: the composite of
  $`m \mapsto m \otimes [\delta]` and $`m \otimes c \mapsto m \cdot \rho(c)` is homotopic to the
  identity.
* {forward}`TauCeti.isHomotopyEquivTmul_pathChainPoint`: tensoring with the point chain of a Moore
  path is a homotopy equivalence.
* {forward}`TauCeti.isQuasiIso_tensorBimoduleMap_pathChainBimodule_iff`,
  {forward}`TauCeti.DGLocalSystem.isQuasiIso_basepointChange_map_iff`: along a path, basepoint
  change preserves and reflects quasi-isomorphisms.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2 and §7.1.
* B. Keller, _Deriving DG categories_, Ann. Sci. École Norm. Sup. (4) 27 (1994), Section 3.
-/

public noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe u w v

variable {B : Type u} [TopologicalSpace B] (R : Type w) [CommRing R] {a b : B}

/-- The map $`\rho : C_*(P_{a\to b} B) \to C_*(\Omega_a B)` of chains induced by appending the
reversal of a Moore path {lean}`δ` from {lean}`a` to {lean}`b`, the push-forward
{name}`TauCeti.cubicalChainModuleToAlgebra` along it. -/
def pathChainToLoopChain (δ : MoorePathBetween B a b) :
    cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R →ₗ[R]
      loopChainAlgebra B a R :=
  cubicalChainModuleToAlgebra R (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun

variable {R}

/-- {name}`pathChainToLoopChain` is the push-forward along appending the reversal of {lean}`δ`, read
in the chain algebra of the loops at {lean}`a`. -/
theorem pathChainToLoopChain_apply (δ : MoorePathBetween B a b)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    pathChainToLoopChain R δ x =
      cubicalChainSumMap R (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun
        (cubicalChainModuleEquiv _ _ R x) :=
  cubicalChainModuleToAlgebra_apply _ x

/-- On a homogeneous chain, {name}`pathChainToLoopChain` is the push-forward of the chain. -/
@[simp]
theorem pathChainToLoopChain_lof (δ : MoorePathBetween B a b) {n : ℕ}
    (c : NormalizedCubicalChain (MoorePathBetween B a b) R n) :
    pathChainToLoopChain R δ (cubicalChainModuleLof _ (MooreLoopSpace B b) R n c) =
      cubicalChainLof (MooreLoopSpace B a) R n
        (NormalizedCubicalChain.map R
          (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun n c) :=
  cubicalChainModuleToAlgebra_lof _ c

/-- {name}`pathChainToLoopChain` is linear for the loops at {lean}`a` acting in front. -/
theorem pathChainToLoopChain_smul (δ : MoorePathBetween B a b) (α : loopChainAlgebra B a R)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    pathChainToLoopChain R δ (α • x) = α * pathChainToLoopChain R δ x :=
  cubicalChainModuleToAlgebra_smul _
    (fun ω γ ↦ MoorePathBetween.loopAppendHomotopyEquiv_symm_smul δ ω γ) α x

/-- {name}`pathChainToLoopChain` preserves cohomological degree. -/
theorem pathChainToLoopChain_mem (δ : MoorePathBetween B a b) {i : ℤ}
    {x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hx : x ∈ cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R i) :
    pathChainToLoopChain R δ x ∈ cubicalChainGrading (MooreLoopSpace B a) R i :=
  cubicalChainModuleToAlgebra_mem _ hx

/-- {name}`pathChainToLoopChain` commutes with the differentials. -/
theorem pathChainToLoopChain_differential (δ : MoorePathBetween B a b)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    pathChainToLoopChain R δ (cubicalChainModuleDifferential _ _ R x) =
      cubicalChainDifferential (MooreLoopSpace B a) R (pathChainToLoopChain R δ x) :=
  cubicalChainModuleToAlgebra_differential _ x

/-- Acting on the $`0`-chain of {lean}`δ` after {name}`pathChainToLoopChain` is the push-forward of
appending $`\delta^{-1}` and then {lean}`δ`. -/
theorem pathChainToLoopChain_smul_pathChainPoint (δ : MoorePathBetween B a b)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    pathChainToLoopChain R δ x • pathChainPoint R δ =
      cubicalChainModuleLinearMap R
        ((MoorePathBetween.append δ a).comp (MoorePathBetween.append δ.symm a)) x := by
  induction x using cubicalChainModule.induction_on with
  | add x x' hx hx' => rw [map_add, add_smul, hx, hx', map_add]
  | lof q c =>
    have h : ((leftActMap (MooreLoopSpace B a) (MoorePathBetween B a b)).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ δ))).comp
          (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun =
        (MoorePathBetween.append δ a).comp (MoorePathBetween.append δ.symm a) :=
      ContinuousMap.ext fun x ↦ MoorePathBetween.ext (by simp [MoorePath.trans_assoc])
    rw [pathChainToLoopChain_lof, pathChainPoint_def, lof_smul_cubicalChainModuleLof,
      cubicalChainModuleLinearMap_lof, ← cubicalChainModuleLof_cast (Nat.add_zero q),
      NormalizedCubicalChain.leftAct_def, ← NormalizedCubicalChain.map_cast,
      NormalizedCubicalChain.crossProduct_point_right, ← h, NormalizedCubicalChain.map_comp,
      NormalizedCubicalChain.map_comp, LinearMap.comp_apply, LinearMap.comp_apply]

/-- *Appending the reversal of {lean}`δ` to the $`0`-chain of a path {lean}`γ` gives the $`0`-chain
of the loop $`\gamma \star \delta^{-1}`.* -/
theorem pathChainToLoopChain_pathChainPoint (δ γ : MoorePathBetween B a b) :
    pathChainToLoopChain R δ (pathChainPoint R γ) =
      cubicalChainPoint (MooreLoopSpace B a) R
        ((MoorePathBetween.loopAppendHomotopyEquiv δ).symm γ) := by
  rw [pathChainPoint_def, pathChainToLoopChain_lof, NormalizedCubicalChain.map_ofCube,
    cubicalChainPoint_def]
  exact congrArg _ (congrArg _ (ContinuousMap.ext fun _ ↦ by simp [SingularCube.point_apply]))

/-- *The $`0`-chain of $`\delta \star \delta^{-1}` is homologous to the unit*: $`\rho([\delta])`
differs from the unit $`[1]` of $`C_*(\Omega_a B)` by a boundary, the prism of the unit along a
homotopy from appending {lean}`δ` and then $`\delta^{-1}` to the identity of $`\Omega_a B`. -/
theorem exists_pathChainToLoopChain_pathChainPoint_eq_one_add (δ : MoorePathBetween B a b) :
    ∃ h : loopChainAlgebra B a R, pathChainToLoopChain R δ (pathChainPoint R δ) =
      1 + cubicalChainDifferential (MooreLoopSpace B a) R h := by
  obtain ⟨H⟩ := (MoorePathBetween.loopAppendHomotopyEquiv δ).left_inv
  refine ⟨-cubicalChainLof (MooreLoopSpace B a) R 1 (NormalizedCubicalChain.prism R H 0
    (NormalizedCubicalChain.ofCube _ R (SingularCube.point 1))), ?_⟩
  have hpt : ((MoorePathBetween.loopAppendHomotopyEquiv δ).invFun.comp
      (MoorePathBetween.loopAppendHomotopyEquiv δ).toFun).comp (SingularCube.point 1) =
      (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun.comp (SingularCube.point δ) :=
    ContinuousMap.ext fun _ ↦ by
      simp [SingularCube.point_apply]
  rw [map_neg, cubicalChainDifferential_lof_succ, NormalizedCubicalChain.boundary_prism_zero]
  simp only [NormalizedCubicalChain.map_ofCube, hpt]
  simp [pathChainPoint_def, ← cubicalChainLof_one, NormalizedCubicalChain.one_def,
    NormalizedCubicalChain.map_ofCube]

/-- *Appending a path is a quasi-isomorphism of left modules*, on elements. For a Moore path
{lean}`δ` from {lean}`a` to {lean}`b`, the map $`C_*(\Omega_a B) \to C_*(P_{a\to b} B)`,
$`\alpha \mapsto \alpha \cdot [\delta]`, which is linear for the loops at {lean}`a` acting in front,
has relative cycles that are relative boundaries: if {lean}`α` is a cycle and
$`\alpha \cdot [\delta] = d w`, then $`\alpha = d \alpha'` and $`\alpha' \cdot [\delta] + d w' = w`
for some $`\alpha'` and $`w'`. -/
theorem exists_cubicalChainDifferential_eq_and_smul_pathChainPoint_add_eq
    (δ : MoorePathBetween B a b) {α : loopChainAlgebra B a R}
    {w : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hα : cubicalChainDifferential (MooreLoopSpace B a) R α = 0)
    (hαw : α • pathChainPoint R δ = cubicalChainModuleDifferential _ _ R w) :
    ∃ (α' : loopChainAlgebra B a R)
      (w' : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R),
      cubicalChainDifferential (MooreLoopSpace B a) R α' = α ∧
        α' • pathChainPoint R δ + cubicalChainModuleDifferential _ _ R w' = w := by
  -- Appending the reversal of `δ` is a homotopy inverse: `ρ(α · [δ]) = α ρ([δ])` differs from `α`
  -- by the product of the cycle `α` with a boundary, and `ρ(w) · [δ]` is homotopic to `w`.
  set dM := cubicalChainModuleDifferential (MoorePathBetween B a b) (MooreLoopSpace B b) R
  set K := pathChainAppendHomotopy R δ a
  have hM := cubicalChainModule_isDGLeftModule (MooreLoopSpace B a) (MoorePathBetween B a b)
    (MooreLoopSpace B b) R
  -- Acting on the cycle `[δ]` commutes with the differentials.
  have hc (γ : loopChainAlgebra B a R) : dM (γ • pathChainPoint R δ) =
      cubicalChainDifferential (MooreLoopSpace B a) R γ • pathChainPoint R δ :=
    hM.leibniz_of_map_eq_zero γ (cubicalChainModuleDifferential_pathChainPoint δ)
  -- Appending `δ⁻¹` and then `δ` is homotopic to the identity through `K`.
  have hρc (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
      pathChainToLoopChain R δ x • pathChainPoint R δ = x + (dM (K x) + K (dM x)) := by
    rw [pathChainToLoopChain_smul_pathChainPoint, pathChainAppendHomotopy_spec, add_sub_cancel]
  -- `ρ([δ]) = 1 + d h`, and the cycle `α` times the boundary `d h` is a boundary `d β`.
  obtain ⟨h, hh⟩ := exists_pathChainToLoopChain_pathChainPoint_eq_one_add (R := R) δ
  obtain ⟨β, hβ⟩ := (loopChain_isDGAlgebra B a R).isDGLeftModule.smul_mem_range_of_map_eq_zero hα
    (LinearMap.mem_range_self (cubicalChainDifferential (MooreLoopSpace B a) R) h)
  -- So `α` bounds `α₀ = ρ(w) - β`.
  have hα₀ : cubicalChainDifferential (MooreLoopSpace B a) R (pathChainToLoopChain R δ w - β) =
      α := by
    rw [map_sub, ← pathChainToLoopChain_differential, ← hαw, pathChainToLoopChain_smul, hh,
      mul_add, mul_one, hβ, smul_eq_mul, add_sub_cancel_right]
  -- What `α₀ · [δ]` misses of `w`, corrected by `d (K w)`, is a cycle `z`.
  set z := w - (pathChainToLoopChain R δ w - β) • pathChainPoint R δ + dM (K w)
  have hz : dM z = 0 := by
    rw [map_add, map_sub, hc, hα₀, ← hαw, hM.sq_zero, sub_self, zero_add]
  have hzw : (pathChainToLoopChain R δ w - β) • pathChainPoint R δ + z = w + dM (K w) := by
    simp only [z]
    abel
  clear_value z
  -- Correct `α₀` by `ρ(z)`, which `z` is homologous to after acting on `[δ]`.
  refine ⟨pathChainToLoopChain R δ w - β + pathChainToLoopChain R δ z, -(K w + K z), ?_, ?_⟩
  · rw [map_add, hα₀, ← pathChainToLoopChain_differential, hz, map_zero, add_zero]
  · rw [add_smul, hρc, hz, map_zero, add_zero, map_neg, map_add dM, ← add_assoc, hzw]
    abel

section Map

variable {X : Type*} [TopologicalSpace X] (f : C(B, X))

/-- Pushing path chains forward along {lean}`f` sends the $`0`-chain of a path to the $`0`-chain of
its image. -/
@[simp]
theorem cubicalChainModuleLinearMap_pathChainPoint (δ : MoorePathBetween B a b) :
    cubicalChainModuleLinearMap R (MoorePathBetween.map f) (pathChainPoint R δ) =
      pathChainPoint R (MoorePathBetween.map f δ) := by
  rw [pathChainPoint_def, pathChainPoint_def, cubicalChainModuleLinearMap_lof,
    NormalizedCubicalChain.map_ofCube]
  congr 2
  exact ContinuousMap.ext fun t ↦ by simp only [ContinuousMap.comp_apply, SingularCube.point_apply]

/-- Appending the reversal of the image of {lean}`δ` after pushing path chains forward along
{lean}`f` is pushing loop chains forward along {lean}`f` after appending the reversal of {lean}`δ`.
-/
theorem pathChainToLoopChain_cubicalChainModuleLinearMap (δ : MoorePathBetween B a b)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    pathChainToLoopChain R (MoorePathBetween.map f δ)
        (cubicalChainModuleLinearMap R (MoorePathBetween.map f) x) =
      loopChainMap R f rfl (pathChainToLoopChain R δ x) := by
  induction x using cubicalChainModule.induction_on with
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  | lof q c =>
    have h : (MoorePathBetween.loopAppendHomotopyEquiv (MoorePathBetween.map f δ)).symm.toFun.comp
        (MoorePathBetween.map f) =
          (MooreLoopSpace.map f rfl).toContinuousMap.comp
            (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun :=
      ContinuousMap.ext fun γ ↦ MooreLoopSpace.ext (by simp)
    rw [cubicalChainModuleLinearMap_lof, pathChainToLoopChain_lof, pathChainToLoopChain_lof,
      loopChainMap_lof, ← LinearMap.comp_apply (NormalizedCubicalChain.map R _ q),
      ← NormalizedCubicalChain.map_comp, h, NormalizedCubicalChain.map_comp, LinearMap.comp_apply]

end Map

section BasepointChange

open BalancedTensorProduct DGRightModuleCat

-- Transport the graded action to the internal gradings used by balanced tensors.
local instance (M : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)) :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B a) R)).opposite.piece
      (InternalGrading.ofDecomposition M.grading).piece := by
  rw [InternalGrading.ofDecomposition_piece]
  exact M.gradedSMul

/-- The right action of the loop chains at {lean}`b` on $`M \otimes C_*(P_{a\to b} B)`, which
instance search does not see through the carrier of the tensor product. -/
instance (M : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)) :
    Module (loopChainAlgebra B b R)ᵐᵒᵖ (tensorBimoduleObj M (pathChainBimodule B a b R)) :=
  (tensorBimoduleObj M (pathChainBimodule B a b R)).moduleOp

/-- The ground ring acts compatibly with the right action of the loop chains at {lean}`b` on
$`M \otimes C_*(P_{a\to b} B)`. -/
instance (M : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)) :
    IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ
      (tensorBimoduleObj M (pathChainBimodule B a b R)) :=
  (tensorBimoduleObj M (pathChainBimodule B a b R)).scalarTower

/-- The right action of the loop chains at {lean}`b` on $`M \otimes C_*(P_{a\to b} B)` is graded. -/
instance (M : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)) :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
      (tensorBimoduleObj M (pathChainBimodule B a b R)).grading :=
  (tensorBimoduleObj M (pathChainBimodule B a b R)).gradedSMul

variable (M : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R))
  (δ : MoorePathBetween B a b)

/-- The map $`M \otimes C_*(P_{a\to b} B) \to M`, $`m \otimes c \mapsto m \cdot \rho(c)`, where
$`\rho` appends the reversal of {lean}`δ`: tensoring $`\rho` with {lean}`M`, followed by the right
action. It is the inclusion of the homotopy retract $`M \otimes C_*(P_{a\to b} B)` into {lean}`M`,
with {forward}`tensorPathChainPoint` as the retraction back. -/
def tensorPathChainAct : tensorBimoduleObj M (pathChainBimodule B a b R) →ₗ[R] M :=
  tensorBimoduleAct M (pathChainBimodule B a b R) (pathChainToLoopChain R δ)
    (pathChainToLoopChain_smul δ)

/-- On pure tensors the map is $`m \otimes c \mapsto m \cdot \rho(c)`. -/
@[simp]
theorem tensorPathChainAct_tmul (m : M)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    tensorPathChainAct M δ (tmul R (loopChainAlgebra B a R) m c) =
      op (pathChainToLoopChain R δ c) • m := by
  rw [tensorPathChainAct, tensorBimoduleAct_tmul]

/-- The map $`M \to M \otimes C_*(P_{a\to b} B)`, $`m \mapsto m \otimes [\delta]`, tensoring with
the $`0`-chain of {lean}`δ`. -/
def tensorPathChainPoint : M →ₗ[R] tensorBimoduleObj M (pathChainBimodule B a b R) :=
  (BalancedTensorProduct.mk R (loopChainAlgebra B a R)).flip (pathChainPoint R δ)

/-- The map back is $`m \mapsto m \otimes [\delta]`. -/
@[simp]
theorem tensorPathChainPoint_apply (m : M) :
    tensorPathChainPoint M δ m = tmul R (loopChainAlgebra B a R) m (pathChainPoint R δ) := by
  rw [tensorPathChainPoint, LinearMap.flip_apply, mk_apply]

variable {M}

/-- The map $`m \otimes c \mapsto m \cdot \rho(c)` commutes with the differentials. -/
theorem differential_tensorPathChainAct
    (z : tensorBimoduleObj M (pathChainBimodule B a b R)) :
    M.differential (tensorPathChainAct M δ z) =
      tensorPathChainAct M δ
        ((tensorBimoduleObj M (pathChainBimodule B a b R)).differential z) := by
  rw [tensorPathChainAct, differential_tensorBimoduleAct _ (pathChainToLoopChain_differential δ)]

/-- The map $`m \otimes c \mapsto m \cdot \rho(c)` preserves the degree. -/
theorem tensorPathChainAct_mem {q : ℤ} {z : tensorBimoduleObj M (pathChainBimodule B a b R)}
    (hz : z ∈ (tensorBimoduleObj M (pathChainBimodule B a b R)).grading q) :
    tensorPathChainAct M δ z ∈ M.grading q := by
  simpa only [add_zero] using map_mem_of_tmul (𝒜 := cubicalChainGrading (MooreLoopSpace B a) R)
    (InternalGrading.ofDecomposition M.grading)
    (InternalGrading.ofDecomposition (pathChainBimodule B a b R).grading) M.grading
    (tensorPathChainAct M δ) 0 (fun {p q m c} hm hc ↦ by
      rw [InternalGrading.ofDecomposition_piece] at hm hc
      have hρ := pathChainToLoopChain_mem δ hc
      rw [← InternalGrading.ofDecomposition_piece (cubicalChainGrading (MooreLoopSpace B a) R)]
        at hρ
      rw [tensorPathChainAct_tmul, add_zero, add_comm]
      exact SetLike.GradedSMul.smul_mem
        ((InternalGrading.op_mem_opposite_piece_iff _ _ _).2 hρ) hm) hz

/-- The map $`m \mapsto m \otimes [\delta]` preserves the degree. -/
theorem tensorPathChainPoint_mem {q : ℤ} {m : M} (hm : m ∈ M.grading q) :
    tensorPathChainPoint M δ m ∈ (tensorBimoduleObj M (pathChainBimodule B a b R)).grading q := by
  rw [tensorPathChainPoint_apply]
  simpa only [add_zero] using
    tmul_mem_tensorBimoduleObj_grading (N := pathChainBimodule B a b R) hm (pathChainPoint_mem δ)

/-- Tensoring with the $`0`-chain of {lean}`δ` commutes with the differentials. -/
theorem differential_tensorPathChainPoint (m : M) :
    (tensorBimoduleObj M (pathChainBimodule B a b R)).differential (tensorPathChainPoint M δ m) =
      tensorPathChainPoint M δ (M.differential m) := by
  rw [tensorPathChainPoint_apply, BalancedTensorProduct.differential_tmul,
    cubicalChainModuleDifferential_pathChainPoint, tmul_zero, add_zero, tensorPathChainPoint_apply]

/-- The map $`m \otimes c \mapsto m \cdot \rho(c)` is natural in {lean}`M`. -/
theorem tensorPathChainAct_tensorBimoduleMap
    {N : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)} (f : M ⟶ N)
    (z : tensorBimoduleObj M (pathChainBimodule B a b R)) :
    tensorPathChainAct N δ (tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R)) z) =
      f (tensorPathChainAct M δ z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' => simp only [map_add, hz, hz']
  | ht m c =>
    rw [tensorBimoduleMap_tmul, tensorPathChainAct_tmul, tensorPathChainAct_tmul,
      DGBimoduleCat.id_apply]
    exact (map_smul f _ m).symm

/-- Tensoring with the $`0`-chain of {lean}`δ` is natural in {lean}`M`. -/
theorem tensorBimoduleMap_tensorPathChainPoint
    {N : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)} (f : M ⟶ N) (m : M) :
    tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R)) (tensorPathChainPoint M δ m) =
      tensorPathChainPoint N δ (f m) := by
  rw [tensorPathChainPoint_apply, tensorPathChainPoint_apply, tensorBimoduleMap_tmul,
    DGBimoduleCat.id_apply]

variable (M) in
/-- The chain homotopy $`m \otimes c \mapsto (-1)^{|m|} m \otimes K(c)` on
$`M \otimes C_*(P_{a\to b} B)`, for the homotopy
$`K = \operatorname{pathChainAppendHomotopy}(R, \delta, a)` growing the retracing suffix. -/
def tensorPathChainHomotopy : tensorBimoduleObj M (pathChainBimodule B a b R) →ₗ[R]
    tensorBimoduleObj M (pathChainBimodule B a b R) :=
  koszulMapRight M.grading (fun hα x ↦ pathChainAppendHomotopy_smul δ a hα x)

/-- On pure tensors, the first factor acquires its Koszul twist. -/
@[simp]
theorem tensorPathChainHomotopy_tmul (m : M)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    tensorPathChainHomotopy M δ (tmul R (loopChainAlgebra B a R) m c) =
      tmul R (loopChainAlgebra B a R) ((InternalGrading.ofDecomposition M.grading).koszulTwist 1 m)
        (pathChainAppendHomotopy R δ a c) :=
  koszulMapRight_tmul _ m c

/-- On a homogeneous first factor of degree {lean}`q`, the homotopy carries the sign $`(-1)^q`. -/
theorem tensorPathChainHomotopy_tmul_of_mem {q : ℤ} {m : M} (hm : m ∈ M.grading q)
    (c : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    tensorPathChainHomotopy M δ (tmul R (loopChainAlgebra B a R) m c) =
      ((q.negOnePow : ℤ) : R) •
        tmul R (loopChainAlgebra B a R) m (pathChainAppendHomotopy R δ a c) :=
  koszulMapRight_tmul_of_mem _ hm c

/-- *$`M \otimes C_*(P_{a\to b} B)` is a homotopy retract of {lean}`M`*: following
$`m \otimes c \mapsto m \cdot \rho(c)` by $`m \mapsto m \otimes [\delta]` is homotopic to the
identity, through {lean}`tensorPathChainHomotopy M δ`. -/
theorem tensorPathChainPoint_tensorPathChainAct
    (z : tensorBimoduleObj M (pathChainBimodule B a b R)) :
    tensorPathChainPoint M δ (tensorPathChainAct M δ z) =
      z + (tensorBimoduleObj M (pathChainBimodule B a b R)).differential
          (tensorPathChainHomotopy M δ z) +
        tensorPathChainHomotopy M δ
          ((tensorBimoduleObj M (pathChainBimodule B a b R)).differential z) := by
  rw [tensorPathChainPoint_apply, tensorPathChainAct, tensorPathChainHomotopy]
  exact tmul_tensorBimoduleAct _ (fun hα x ↦ pathChainAppendHomotopy_smul δ a hα x)
    (fun x ↦ (pathChainAppendHomotopy_spec δ a x).symm)
    (pathChainToLoopChain_smul_pathChainPoint δ) z

/-- *Changing the basepoint preserves quasi-isomorphisms.* For every quasi-isomorphism
$`f : M \to N` of DG local systems at {lean}`a`, the tensored morphism
$`f \otimes 1 : M \otimes C_*(P_{a\to b} B) \to N \otimes C_*(P_{a\to b} B)` of DG local systems at
{lean}`b` is a quasi-isomorphism. So the ordinary tensor product with the path bimodule already
computes the derived one. -/
theorem isQuasiIso_tensorBimoduleMap_pathChainBimodule
    {M N : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)} {f : M ⟶ N}
    (hf : IsQuasiIso f) : IsQuasiIso (tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R))) := by
  rcases isEmpty_or_nonempty (MoorePathBetween B a b) with hB | hB
  · -- Without Moore paths from `a` to `b`, both tensor products vanish.
    exact DGRightModuleHom.isQuasiIso_of_subsingleton _
  · obtain ⟨δ⟩ := hB
    exact DGRightModuleHom.isQuasiIso_of_homotopyRetract
      (tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R))) (f.toLinearMap.restrictScalars R)
      ((DGRightModuleHom.isQuasiIso_iff_forall_exists f).1 hf)
      (tensorPathChainAct M δ) (tensorPathChainPoint M δ) (tensorPathChainHomotopy M δ)
      (tensorPathChainAct N δ) (tensorPathChainPoint N δ) (tensorPathChainHomotopy N δ)
      (differential_tensorPathChainAct δ) (differential_tensorPathChainPoint δ)
      (differential_tensorPathChainAct δ) (differential_tensorPathChainPoint δ)
      (tensorPathChainPoint_tensorPathChainAct δ) (tensorPathChainPoint_tensorPathChainAct δ)
      (tensorPathChainAct_tensorBimoduleMap δ f) (tensorBimoduleMap_tensorPathChainPoint δ f)

variable (M) in
/-- *{lean}`M` is a homotopy retract of $`M \otimes C_*(P_{a\to b} B)`*: following
$`m \mapsto m \otimes [\delta]` by $`m \otimes c \mapsto m \cdot \rho(c)` is the right action of
$`\rho([\delta])`, the $`0`-chain of $`\delta \star \delta^{-1}`, which is homotopic to the identity
since $`\rho([\delta])` differs from the unit by a boundary. -/
theorem exists_tensorPathChainAct_tensorPathChainPoint :
    ∃ K : M →ₗ[R] M, ∀ m, tensorPathChainAct M δ (tensorPathChainPoint M δ m) =
      m + M.differential (K m) + K (M.differential m) := by
  obtain ⟨h, hh⟩ := exists_pathChainToLoopChain_pathChainPoint_eq_one_add (R := R) δ
  refine ⟨DistribSMul.toLinearMap R M (op h) ∘ₗ
    (InternalGrading.ofDecomposition M.grading).koszulTwist 1, fun m ↦ ?_⟩
  rw [tensorPathChainPoint_apply, tensorPathChainAct_tmul, hh, MulOpposite.op_add, add_smul,
    op_one, one_smul, M.isDGRightModule.op_map_smul_eq_add h m, add_assoc]
  simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply]

variable (M) in
/-- *Tensoring with the point chain of a Moore path is a homotopy equivalence*: for a Moore path
{lean}`δ` from {lean}`a` to {lean}`b`, the map $`M \to M \otimes C_*(P_{a\to b} B)`,
$`m \mapsto m \otimes [\delta]`, has the homotopy inverse $`m \otimes c \mapsto m \cdot \rho(c)`
({name}`TauCeti.tensorPathChainPoint_tensorPathChainAct`,
{name}`TauCeti.exists_tensorPathChainAct_tensorPathChainPoint`). -/
theorem isHomotopyEquivTmul_pathChainPoint :
    IsHomotopyEquivTmul M (pathChainBimodule B a b R) (pathChainPoint R δ) := by
  obtain ⟨K, hK⟩ := exists_tensorPathChainAct_tensorPathChainPoint M δ
  refine isHomotopyEquivTmul_iff.2 ⟨tensorPathChainAct M δ,
    fun _ _ ht ↦ tensorPathChainAct_mem δ ht, differential_tensorPathChainAct δ,
    ⟨K, fun m ↦ ?_⟩, tensorPathChainHomotopy M δ, fun t ↦ ?_⟩
  · rw [← hK, tensorPathChainPoint_apply]
  · rw [← tensorPathChainPoint_tensorPathChainAct, tensorPathChainPoint_apply]

/-- *Changing the basepoint reflects quasi-isomorphisms.* If a Moore path joins {lean}`a` to
{lean}`b`, a morphism $`f : M \to N` of DG local systems at {lean}`a` is a quasi-isomorphism as soon
as $`f \otimes 1 : M \otimes C_*(P_{a\to b} B) \to N \otimes C_*(P_{a\to b} B)` is one. -/
theorem isQuasiIso_of_isQuasiIso_tensorBimoduleMap_pathChainBimodule
    (hab : Nonempty (MoorePathBetween B a b))
    {M N : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)} {f : M ⟶ N}
    (hf : IsQuasiIso (tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R)))) : IsQuasiIso f := by
  obtain ⟨δ⟩ := hab
  obtain ⟨KM, hKM⟩ := exists_tensorPathChainAct_tensorPathChainPoint M δ
  obtain ⟨KN, hKN⟩ := exists_tensorPathChainAct_tensorPathChainPoint N δ
  exact DGRightModuleHom.isQuasiIso_of_homotopyRetract f
    ((tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R))).toLinearMap.restrictScalars R)
    ((DGRightModuleHom.isQuasiIso_iff_forall_exists _).1 hf)
    (tensorPathChainPoint M δ) (tensorPathChainAct M δ) KM
    (tensorPathChainPoint N δ) (tensorPathChainAct N δ) KN
    (differential_tensorPathChainPoint δ) (differential_tensorPathChainAct δ)
    (differential_tensorPathChainPoint δ) (differential_tensorPathChainAct δ) hKM hKN
    (fun m ↦ (tensorBimoduleMap_tensorPathChainPoint δ f m).symm)
    (fun z ↦ (tensorPathChainAct_tensorBimoduleMap δ f z).symm)

/-- *Along a Moore path, changing the basepoint preserves and reflects quasi-isomorphisms*:
$`f \otimes 1` is a quasi-isomorphism exactly when {lean}`f` is. -/
theorem isQuasiIso_tensorBimoduleMap_pathChainBimodule_iff
    (hab : Nonempty (MoorePathBetween B a b))
    {M N : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R)} {f : M ⟶ N} :
    IsQuasiIso (tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R))) ↔ IsQuasiIso f :=
  ⟨isQuasiIso_of_isQuasiIso_tensorBimoduleMap_pathChainBimodule hab,
    isQuasiIso_tensorBimoduleMap_pathChainBimodule⟩

end BasepointChange

namespace DGLocalSystem

variable (R a b) in
/-- *Basepoint change* of DG local systems from {lean}`a` to {lean}`b`: the tensor product
$`\mathcal{F} \mapsto \mathcal{F} \otimes_{C_*(\Omega_a B)} C_*(P_{a\to b} B)` with the chain
bimodule of Moore paths from {lean}`a` to {lean}`b`. On morphisms it is
$`\varphi \mapsto \varphi \otimes 1` ({forward}`TauCeti.DGLocalSystem.basepointChange_map`), so
along a Moore path it preserves and reflects quasi-isomorphisms
({forward}`TauCeti.DGLocalSystem.isQuasiIso_basepointChange_map_iff`).
-/
@[expose] def basepointChange : DGLocalSystem.{v} B a R ⥤ DGLocalSystem.{max v u w} B b R :=
  DGRightModuleCat.tensorBimoduleFunctor.flip.obj (pathChainBimodule B a b R)

/-- Basepoint change sends $`\mathcal{F}` to
$`\mathcal{F} \otimes_{C_*(\Omega_a B)} C_*(P_{a\to b} B)`. -/
@[simp]
theorem basepointChange_obj (M : DGLocalSystem.{v} B a R) :
    (basepointChange R a b).obj M =
      DGRightModuleCat.tensorBimoduleObj M (pathChainBimodule B a b R) :=
  (rfl)

/-- Basepoint change sends {lean}`φ` to $`\varphi \otimes 1`. -/
@[simp]
theorem basepointChange_map {M N : DGLocalSystem.{v} B a R} (φ : M ⟶ N) :
    (basepointChange R a b).map φ =
      DGRightModuleCat.tensorBimoduleMap φ (𝟙 (pathChainBimodule B a b R)) :=
  (rfl)

/-- *Along a Moore path, basepoint change preserves and reflects quasi-isomorphisms.* -/
theorem isQuasiIso_basepointChange_map_iff (hab : Nonempty (MoorePathBetween B a b))
    {M N : DGLocalSystem.{v} B a R} (φ : M ⟶ N) :
    DGRightModuleCat.IsQuasiIso ((basepointChange R a b).map φ) ↔
      DGRightModuleCat.IsQuasiIso φ :=
  isQuasiIso_tensorBimoduleMap_pathChainBimodule_iff hab

end DGLocalSystem

end TauCeti
