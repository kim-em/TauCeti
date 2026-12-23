/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BasepointChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Concatenation
public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the basepoint twice

A DG local system at $`a`, a right DG module $`M` over the chain algebra $`C_*(\Omega_a B)`, changes
its basepoint to $`b` by tensoring with the chain bimodule $`C_*(P_{a \to b} B)` of Moore paths from
$`a` to $`b`. This file compares two successive changes of basepoint, along the paths from $`a` to
$`b` and then along those from $`b` to $`c`, with the single change along the paths from $`a` to
$`c`. Reassociating the tensor products and concatenating the path chains gives a morphism of DG
local systems at $`c` ({forward}`TauCeti.tensorPathChainConcat`),

$`(M \otimes C_*(P_{a \to b} B)) \otimes C_*(P_{b \to c} B) \longrightarrow M \otimes C_*(P_{a \to c} B)`,
$`(m \otimes \sigma) \otimes \tau \mapsto m \otimes (\sigma \star \tau)`,

and it is a quasi-isomorphism as soon as $`a` and $`b` are joined by a Moore path
({forward}`TauCeti.isQuasiIso_tensorPathChainConcat`). So the composite of two changes of basepoint
is the change along the composite, through a specified quasi-isomorphism. For $`c = a`, changing the
basepoint to $`b` and back gives, up to quasi-isomorphism, the tensor product of $`M` with the
chains on the Moore paths from $`a` to itself.

The proof shows that both sides are homotopy retracts of $`M`, compatibly with the morphism. For a
Moore path $`\delta` from $`a` to $`c`, the map
$`m \otimes \sigma \mapsto m \cdot \rho_{\delta}(\sigma)`, where $`\rho_{\delta}` appends the
reversal of $`\delta`, and the map $`m \mapsto m \otimes [\delta]` back make
$`M \otimes C_*(P_{a \to c} B)` a homotopy retract of $`M`
({name}`TauCeti.tensorPathChainPoint_tensorPathChainAct`). For Moore paths $`\gamma` from $`a` to
$`b` and $`\delta` from $`b` to $`c`, doing this along $`\gamma` and then along $`\delta` makes
$`(M \otimes C_*(P_{a \to b} B)) \otimes C_*(P_{b \to c} B)` a homotopy retract of $`M` as well. The
morphism carries $`(m \otimes [\gamma]) \otimes [\delta]` to $`m \otimes [\gamma \star \delta]`, and
since reversing a concatenation of Moore paths concatenates the reversals in the opposite order,
$`\rho_{\gamma \star \delta}(\sigma \star \tau) = \rho_{\gamma}(\sigma \cdot \rho_{\delta}(\tau))`
({forward}`TauCeti.pathChainToLoopChain_trans_pathChainConcat`). A morphism compatible in this way
with two homotopy retractions onto the same module is a quasi-isomorphism
({name}`TauCeti.DGRightModuleHom.isQuasiIso_of_homotopyRetract`). None of the maps of the
retractions needs to be linear over the loops at $`c`.

## Main definitions

* {forward}`TauCeti.tensorPathChainConcat`: the composite change of basepoint
  $`(M \otimes C_*(P_{a \to b} B)) \otimes C_*(P_{b \to c} B) \longrightarrow M \otimes C_*(P_{a \to c} B)`.
* {forward}`TauCeti.tensorPathChainConcatNatTrans`: the composite change of basepoint, as a natural
  transformation from changing along $`a \to b` and then $`b \to c` to changing along $`a \to c`.

## Main results

* {forward}`TauCeti.tensorPathChainConcat_tmul`: on pure tensors it concatenates the path chains.
* {forward}`TauCeti.tensorPathChainConcat_naturality`: the composite change of basepoint is natural
  in the DG local system.
* {forward}`TauCeti.pathChainToLoopChain_trans_pathChainConcat`:
  $`\rho_{\gamma \star \delta}(\sigma \star \tau) = \rho_{\gamma}(\sigma \cdot \rho_{\delta}(\tau))`.
* {forward}`TauCeti.isQuasiIso_tensorPathChainConcat`: if $`a` and $`b` are joined by a Moore path,
  the composite change of basepoint is a quasi-isomorphism.
* {forward}`TauCeti.BimoduleContinuationCocycle.continuationHom_map_pathChainConcat_comp`: two
  continuation cocycles through the path chains from $`a` to $`b` and from $`b` to $`c` compose to
  one through the path chains from $`a` to $`c`, whose continuation map is the composite of the two
  followed by {forward}`TauCeti.tensorPathChainConcat`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2 and §7.1.
-/

public noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe u w v uP

variable {B : Type u} [TopologicalSpace B] {R : Type w} [CommRing R]

section Concatenation

variable {a b c : B}

/-- *Appending the reversal of a concatenation*: $`\rho_{\gamma \star \delta}(\sigma \star \tau)` is
$`\rho_{\gamma}(\sigma \cdot \rho_{\delta}(\tau))`, for the maps $`\rho` of
{name}`TauCeti.pathChainToLoopChain` and the loops at {lean}`b` acting on $`\sigma` from behind. On
paths both sides append $`\delta^{-1}` and then $`\gamma^{-1}` to $`\sigma \star \tau`. -/
theorem pathChainToLoopChain_trans_pathChainConcat (γ : MoorePathBetween B a b)
    (δ : MoorePathBetween B b c)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R)
    (y : cubicalChainModule (MoorePathBetween B b c) (MooreLoopSpace B c) R) :
    pathChainToLoopChain R (γ.trans δ)
        (pathChainConcat B a b c R (tmul R (loopChainAlgebra B b R) x y)) =
      pathChainToLoopChain R γ (op (pathChainToLoopChain R δ y) • x) := by
  rw [pathChainToLoopChain_apply, pathChainToLoopChain_apply, pathChainToLoopChain_apply,
    cubicalChainModuleEquiv_op_smul,
    pathChainConcat_tmul, cubicalChainModuleEquiv_cubicalChainPairing,
    cubicalChainSumMap_cubicalChainSumPairing
      (g := (MoorePathBetween.loopAppendHomotopyEquiv γ).symm.toFun),
    cubicalChainSumMap_cubicalChainSumPairing_of_comp (h := ContinuousMap.id _)
      (h' := (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.toFun)
      (f' := (MoorePathBetween.loopAppendHomotopyEquiv γ).symm.toFun.comp
        (actMap (MoorePathBetween B a b) (MooreLoopSpace B b))),
    cubicalChainSumMap_id, LinearMap.id_apply]
  intro p q
  ext1
  simp [actMap_apply, MoorePathBetween.toMoorePath_rightAct, MoorePath.trans_assoc,
    MoorePath.symm_trans]

end Concatenation

section CompositeChange

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

variable {a : B} (M : DGRightModuleCat.{w, max u w, v} (loopChain_isDGAlgebra B a R))

/-- *Changing the basepoint twice*: the morphism
$`(M \otimes C_*(P_{a \to b} B)) \otimes C_*(P_{b \to c} B) \longrightarrow M \otimes C_*(P_{a \to c} B)`
of DG local systems at {lean}`c`,
$`(m \otimes \sigma) \otimes \tau \mapsto m \otimes (\sigma \star \tau)`, from the change of
basepoint of {lean}`M` along the paths from {lean}`a` to {lean}`b` and then along the paths from
{lean}`b` to {lean}`c`, to its change along the paths from {lean}`a` to {lean}`c`. It is the
reassociation of the tensor products followed by the concatenation of path chains. -/
def tensorPathChainConcat (b c : B) :
    tensorBimoduleObj (tensorBimoduleObj M (pathChainBimodule B a b R))
        (pathChainBimodule B b c R) ⟶
      tensorBimoduleObj M (pathChainBimodule B a c R) :=
  DGBimoduleCat.forgetToRightModuleCat.map
    ((DGBimoduleCat.tensorAssoc M.toScalarBimodule (pathChainBimodule B a b R)
        (pathChainBimodule B b c R)).hom ≫
      DGBimoduleCat.tensorMap (𝟙 M.toScalarBimodule) (pathChainConcat B a b c R))

/-- On pure tensors, the composite change of basepoint concatenates the path chains. -/
@[simp]
theorem tensorPathChainConcat_tmul {b c : B} (m : M)
    (x : cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R)
    (y : cubicalChainModule (MoorePathBetween B b c) (MooreLoopSpace B c) R) :
    tensorPathChainConcat M b c (tmul R (loopChainAlgebra B b R)
        (tmul R (loopChainAlgebra B a R) m x : tensorBimoduleObj M (pathChainBimodule B a b R))
          y) =
      tmul R (loopChainAlgebra B a R) m
        (pathChainConcat B a b c R (tmul R (loopChainAlgebra B b R) x y)) := by
  rw [tensorPathChainConcat, DGBimoduleCat.forgetToRightModuleCat_map]
  -- The bundled bimodule lemmas apply once the morphism is read in the bimodule category.
  refine (DGBimoduleCat.comp_apply _ _ _).trans ?_
  rw [DGBimoduleCat.tensorAssoc_hom_tmul, DGBimoduleCat.tensorMap_tmul, DGBimoduleCat.id_apply]

/-- *Composing changes of basepoint is natural* in the DG local system. -/
theorem tensorPathChainConcat_naturality {N : DGRightModuleCat.{w, max u w, v}
    (loopChain_isDGAlgebra B a R)} (f : M ⟶ N) (b c : B) :
    tensorBimoduleMap (tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R)))
          (𝟙 (pathChainBimodule B b c R)) ≫ tensorPathChainConcat N b c =
      tensorPathChainConcat M b c ≫ tensorBimoduleMap f (𝟙 (pathChainBimodule B a c R)) := by
  refine tensorBimoduleObj_hom_ext fun w y ↦ ?_
  induction w using BalancedTensorProduct.induction_on with
  | ht m x =>
    rw [DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply, tensorBimoduleMap_tmul,
      tensorBimoduleMap_tmul, DGBimoduleCat.id_apply, DGBimoduleCat.id_apply,
      tensorPathChainConcat_tmul, tensorPathChainConcat_tmul, tensorBimoduleMap_tmul,
      DGBimoduleCat.id_apply]
  | ha w w' hw hw' => simp only [add_tmul, map_add, hw, hw']

variable {M} {b c : B}

/-- Following the composite change of basepoint by
$`m \otimes \sigma \mapsto m \cdot \rho_{\gamma \star \delta}(\sigma)` is the map
$`n \otimes \tau \mapsto n \cdot \rho_{\delta}(\tau)` of the change along {lean}`δ`, followed by the
map $`m \otimes \sigma \mapsto m \cdot \rho_{\gamma}(\sigma)` of the change along {lean}`γ`. -/
theorem tensorPathChainAct_trans_tensorPathChainConcat (γ : MoorePathBetween B a b)
    (δ : MoorePathBetween B b c)
    (z : tensorBimoduleObj (tensorBimoduleObj M (pathChainBimodule B a b R))
      (pathChainBimodule B b c R)) :
    tensorPathChainAct M (γ.trans δ) (tensorPathChainConcat M b c z) =
      tensorPathChainAct M γ
        (tensorPathChainAct (tensorBimoduleObj M (pathChainBimodule B a b R)) δ z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' => rw [map_add, map_add, map_add, hz, hz', map_add]
  | ht n y =>
    induction n using BalancedTensorProduct.induction_on with
    | ha n n' hn hn' => rw [add_tmul, map_add, map_add, map_add, hn, hn', map_add]
    | ht m x =>
      rw [tensorPathChainConcat_tmul, tensorPathChainAct_tmul, tensorPathChainAct_tmul,
        smul_tmul_right, tensorPathChainAct_tmul, pathChainToLoopChain_trans_pathChainConcat]

/-- The composite change of basepoint sends $`(m \otimes [\gamma]) \otimes [\delta]` to
$`m \otimes [\gamma \star \delta]`. -/
theorem tensorPathChainConcat_tensorPathChainPoint (γ : MoorePathBetween B a b)
    (δ : MoorePathBetween B b c) (m : M) :
    tensorPathChainConcat M b c
        (tensorPathChainPoint _ δ (tensorPathChainPoint M γ m)) =
      tensorPathChainPoint M (γ.trans δ) m := by
  rw [tensorPathChainPoint_apply, tensorPathChainPoint_apply, tensorPathChainConcat_tmul,
    tensorPathChainPoint_apply, pathChainConcat_tmul]
  simp only [pathChainPoint_def]
  rw [cubicalChainPairing_lof_point_left, cubicalChainModuleLinearMap_lof,
    NormalizedCubicalChain.map_ofCube]
  congr 3
  ext1
  simp

/-- The two changes of basepoint, along {lean}`γ` and then along {lean}`δ`, make
$`(M \otimes C_*(P_{a \to b} B)) \otimes C_*(P_{b \to c} B)` a homotopy retract of {lean}`M`:
following $`z \mapsto \rho_{\gamma}(\rho_{\delta}(z))` by
$`m \mapsto (m \otimes [\gamma]) \otimes [\delta]` is homotopic to the identity, through the
homotopy of the second change and the first homotopy carried along the second change. -/
private theorem tensorPathChainPoint_tensorPathChainAct_trans (γ : MoorePathBetween B a b)
    (δ : MoorePathBetween B b c)
    (z : tensorBimoduleObj (tensorBimoduleObj M (pathChainBimodule B a b R))
      (pathChainBimodule B b c R)) :
    let N := tensorBimoduleObj M (pathChainBimodule B a b R)
    let K := tensorPathChainHomotopy N δ +
      tensorPathChainPoint N δ ∘ₗ tensorPathChainHomotopy M γ ∘ₗ tensorPathChainAct N δ
    tensorPathChainPoint N δ (tensorPathChainPoint M γ
        (tensorPathChainAct M γ (tensorPathChainAct N δ z))) =
      z + (tensorBimoduleObj N (pathChainBimodule B b c R)).differential (K z) +
        K ((tensorBimoduleObj N (pathChainBimodule B b c R)).differential z) := by
  intro N K
  have h := tensorPathChainPoint_tensorPathChainAct γ (tensorPathChainAct N δ z)
  rw [differential_tensorPathChainAct] at h
  rw [h, map_add, map_add, tensorPathChainPoint_tensorPathChainAct δ, LinearMap.add_apply,
    LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, differential_tensorPathChainPoint]
  abel

variable (M) in
/-- *Changing the basepoint twice is changing it once*: if {lean}`a` and {lean}`b` are joined by a
Moore path, the composite change of basepoint
$`(M \otimes C_*(P_{a \to b} B)) \otimes C_*(P_{b \to c} B) \to M \otimes C_*(P_{a \to c} B)` is a
quasi-isomorphism of DG local systems at {lean}`c`. The hypothesis cannot be dropped: without a path
from {lean}`a` to {lean}`b` the source vanishes, while the target need not. -/
theorem isQuasiIso_tensorPathChainConcat (h : Nonempty (MoorePathBetween B a b)) :
    IsQuasiIso (tensorPathChainConcat M b c) := by
  obtain ⟨γ⟩ := h
  let N := tensorBimoduleObj M (pathChainBimodule B a b R)
  -- Instance search does not see the graded actions on a tensor product through its carrier.
  let := (tensorBimoduleObj N (pathChainBimodule B b c R)).gradedSMul
  rcases isEmpty_or_nonempty (MoorePathBetween B b c) with hc | ⟨⟨δ⟩⟩
  · -- Without Moore paths from `b` to `c` there are none from `a` to `c`, so both sides vanish.
    have : IsEmpty (MoorePathBetween B a c) := ⟨fun η ↦ hc.false (γ.symm.trans η)⟩
    rw [IsQuasiIso, DGRightModuleHom.isQuasiIso_iff_forall_exists]
    exact fun _ _ _ _ ↦ ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · -- Both sides are homotopy retracts of `M`, compatibly with the composite change.
    refine DGRightModuleHom.isQuasiIso_of_homotopyRetract (tensorPathChainConcat M b c)
      (LinearMap.id : M →ₗ[R] M) (dM₀ := M.differential) (dN₀ := M.differential)
      (fun x y _ hxy ↦ ⟨y, 0, hxy.symm, by rw [map_zero, add_zero, LinearMap.id_apply]⟩)
      (tensorPathChainAct M γ ∘ₗ tensorPathChainAct N δ)
      (tensorPathChainPoint N δ ∘ₗ tensorPathChainPoint M γ)
      (tensorPathChainHomotopy N δ +
        tensorPathChainPoint N δ ∘ₗ tensorPathChainHomotopy M γ ∘ₗ tensorPathChainAct N δ)
      (tensorPathChainAct M (γ.trans δ)) (tensorPathChainPoint M (γ.trans δ))
      (tensorPathChainHomotopy M (γ.trans δ)) (fun z ↦ ?_) (fun m ↦ ?_)
      (differential_tensorPathChainAct _) (differential_tensorPathChainPoint _)
      (tensorPathChainPoint_tensorPathChainAct_trans γ δ)
      (tensorPathChainPoint_tensorPathChainAct _)
      (tensorPathChainAct_trans_tensorPathChainConcat γ δ)
      (tensorPathChainConcat_tensorPathChainPoint γ δ)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, differential_tensorPathChainAct,
        differential_tensorPathChainAct]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, differential_tensorPathChainPoint,
        differential_tensorPathChainPoint]

end CompositeChange

section Naturality

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

variable {a : B}

variable (B R)

/-- *The composite change of basepoint as a natural transformation*: changing the basepoint of DG
local systems along the paths from {lean}`a` to {lean}`b` and then along the paths from {lean}`b` to
{lean}`c` maps to changing it along the paths from {lean}`a` to {lean}`c`, by
$`(m \otimes \sigma) \otimes \tau \mapsto m \otimes (\sigma \star \tau)`. -/
def tensorPathChainConcatNatTrans (a b c : B) :
    tensorBimoduleFunctor.{w, max u w, max u w, max u w v, max u w}.flip.obj
          (pathChainBimodule B a b R) ⋙
        tensorBimoduleFunctor.flip.obj (pathChainBimodule B b c R) ⟶
      tensorBimoduleFunctor.flip.obj (pathChainBimodule B a c R) where
  app M := tensorPathChainConcat M b c
  naturality _ _ f := tensorPathChainConcat_naturality _ f b c

/-- The components of {name}`TauCeti.tensorPathChainConcatNatTrans` are
{name}`TauCeti.tensorPathChainConcat`. -/
@[simp]
theorem tensorPathChainConcatNatTrans_app (a b c : B)
    (M : DGRightModuleCat.{w, max u w, max u w v} (loopChain_isDGAlgebra B a R)) :
    (tensorPathChainConcatNatTrans.{u, w, v} B R a b c).app M = tensorPathChainConcat M b c :=
  (rfl)

end Naturality

/-! ### Composing continuation cocycles through the path chains -/

section Continuation

variable {a b c : B} {P Q S : Type uP} [Fintype P] [Fintype Q] [Fintype S]
  {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  {mP : TwistingCocycle (R := R) (A := loopChainAlgebra B a R)
    (cubicalChainGrading (MooreLoopSpace B a) R) (cubicalChainDifferential (MooreLoopSpace B a) R)
    P ind}
  {mQ : TwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    Q indQ}
  {mS : TwistingCocycle (R := R) (A := loopChainAlgebra B c R)
    (cubicalChainGrading (MooreLoopSpace B c) R) (cubicalChainDifferential (MooreLoopSpace B c) R)
    S indS}

/-- *Two changes of basepoint by continuation cocycles compose*: for continuation cocycles
{lean}`ν₁` through the chains on the Moore paths from {lean}`a` to {lean}`b` and {lean}`ν₂` through
those from {lean}`b` to {lean}`c`, the composite cocycle with the path chains concatenated is a
continuation cocycle through the chains on the Moore paths from {lean}`a` to {lean}`c`. Its
continuation map is the continuation map of {lean}`ν₁`, followed by that of {lean}`ν₂`, followed by
the composite change of basepoint {name}`TauCeti.tensorPathChainConcat` in the coefficients. -/
theorem BimoduleContinuationCocycle.continuationHom_map_pathChainConcat_comp
    (ν₁ : BimoduleContinuationCocycle mP mQ (pathChainBimodule B a b R))
    (ν₂ : BimoduleContinuationCocycle mQ mS (pathChainBimodule B b c R))
    (M : DGRightModuleCat.{w, max u w, max u w v} (loopChain_isDGAlgebra B a R)) :
    -- The coefficients live in `max u w v`, which unification cannot split as the
    -- `max uM uN` of `BimoduleContinuationCocycle.continuationHom`: the universes are explicit.
    BimoduleContinuationCocycle.continuationHom.{w, max u w, max u w, v, max u w, uP} M
        ((ν₁.comp ν₂).map (pathChainConcat B a b c R)) =
      BimoduleContinuationCocycle.continuationHom.{w, max u w, max u w, v, max u w, uP} M ν₁ ≫
        BimoduleContinuationCocycle.continuationHom.{w, max u w, max u w, v, max u w, uP}
          (tensorBimoduleObj M (pathChainBimodule B a b R)) ν₂ ≫
        -- The coefficient modules are given by unification, as in
        -- `BimoduleContinuationCocycle.continuationHom_map_comp`.
        @TwistingCocycle.twistedCochainComplexMap (m := mS)
          (hM := (tensorBimoduleObj (tensorBimoduleObj M (pathChainBimodule B a b R))
            (pathChainBimodule B b c R)).isDGRightModule)
          (hN := (tensorBimoduleObj M (pathChainBimodule B a c R)).isDGRightModule)
          (f := tensorPathChainConcat M b c) .. :=
  BimoduleContinuationCocycle.continuationHom_map_comp.{w, max u w, max u w, max u w, v, max u w,
    uP} ν₁ ν₂ _ M

end Continuation

end TauCeti
