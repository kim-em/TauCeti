/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.FactFinrank
public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthonormal frame bundle as a principal bundle

Let $`E \to B` be a vector bundle over an {name}`RCLike` field $`\mathbb{k}` with finite-dimensional
model fibre $`F` and fibre inner products with continuous norm, and let $`V` be an inner product
space with the dimension of $`F`. The orthonormal frames of $`E` modelled on $`V` form
$`\operatorname{OrthonormalFrameBundle}(\mathbb{k}, F, E, V)`, a type of pairs of a base point and a
frame. This file presents the same frames as the fibres of a bundle
$`\operatorname{Fiber}(\mathbb{k}, F, E, V)`
({forward}`TauCeti.OrthonormalFrameBundle.Fiber`) over $`B`, with fibre over $`b` the frames given
by the $`\mathbb{k}`-linear isometric equivalences from $`V` to $`E(b)`, so that Mathlib's fibre
bundle API and Tau Ceti's principal bundle API ({name}`TauCeti.PrincipalBundle`) apply. For
$`\mathbb{k} = \mathbb{C}` this is the unitary frame bundle of a Hermitian vector bundle, a
principal $`U(n)`-bundle; for $`\mathbb{k} = \mathbb{R}` it is the orthonormal frame bundle of a
Riemannian vector bundle, a principal $`O(n)`-bundle. In both cases the structure group is the
unitary group {name}`unitary` of the continuous $`\mathbb{k}`-linear endomorphisms of $`V` with its
operator-norm topology, acting on the right by precomposition.

The total space of $`\operatorname{Fiber}(\mathbb{k}, F, E, V)` is identified with
$`\operatorname{OrthonormalFrameBundle}(\mathbb{k}, F, E, V)`
({forward}`TauCeti.OrthonormalFrameBundle.totalSpaceHomeomorph`) and carries the topology making
this a homeomorphism, the topology of pointwise convergence of frames. Each fibre carries the
subspace topology. The model fibre $`F` is a parameter of
{forward (full := TauCeti.OrthonormalFrameBundle.Fiber)}`Fiber` because the topology of the total
space of $`E`, and hence of the frames, is read through it.

Every trivialization of the frame bundle transports to a trivialization of
$`\operatorname{Fiber}(\mathbb{k}, F, E, V)`
({forward}`Bundle.Trivialization.orthonormalFrameBundleFiber`), which is equivariant exactly when
the original one is equivariant over its base set. In particular the trivializations by Gram–Schmidt
local frames ({name}`Bundle.Trivialization.orthonormalFrameBundle`) give equivariant
trivializations. The fibre bundle structure
({forward}`TauCeti.OrthonormalFrameBundle.instFiberBundleFiber`) takes as atlas the Gram–Schmidt
trivializations over the trivializations in the atlas of $`E`, with preferred trivialization at $`x`
the one over the preferred trivialization of $`E` at $`x`, so it is a principal bundle
({forward}`TauCeti.OrthonormalFrameBundle.instPrincipalBundleFiber`). The division map of any
principal bundle structure on $`\operatorname{Fiber}(\mathbb{k}, F, E, V)` sends two frames
$`\varphi, \psi` of $`E(b)` to the unitary transformation $`\varphi^{-1} \circ \psi`
({forward}`TauCeti.OrthonormalFrameBundle.division_eq`). The dimension condition is supplied as an
instance of {name}`Fact` stating
$`\operatorname{finrank}_{\mathbb{k}} V = \operatorname{finrank}_{\mathbb{k}} F`
({name}`Module.finrank`), which holds by instance when $`V = F`
({name}`TauCeti.instFactFinrankEqSelf`).

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.Fiber`: its fibre
  $`\operatorname{Fiber}(\mathbb{k}, F, E, V)(b)` over $`b` is the orthonormal frames of $`E(b)`
  modelled on $`V`.
* {forward}`TauCeti.OrthonormalFrameBundle.totalSpaceHomeomorph`: the total space of
  $`\operatorname{Fiber}(\mathbb{k}, F, E, V)` is homeomorphic to
  $`\operatorname{OrthonormalFrameBundle}(\mathbb{k}, F, E, V)`.
* {forward}`Bundle.Trivialization.orthonormalFrameBundleFiber`: a trivialization of the frame bundle
  as a trivialization of $`\operatorname{Fiber}(\mathbb{k}, F, E, V)`.
* {forward}`TauCeti.OrthonormalFrameBundle.instFiberBundleFiber`,
  {forward}`TauCeti.OrthonormalFrameBundle.instPrincipalBundleFiber`:
  $`\operatorname{Fiber}(\mathbb{k}, F, E, V)` is a principal bundle with structure group
  {name}`unitary` of the continuous $`\mathbb{k}`-linear operators on $`V`.

## Main results

* {forward}`Bundle.Trivialization.isEquivariant_orthonormalFrameBundleFiber_iff`: a trivialization
  of the frame bundle gives an equivariant trivialization of
  $`\operatorname{Fiber}(\mathbb{k}, F, E, V)` exactly when it is equivariant over its base set.
* {forward}`TauCeti.OrthonormalFrameBundle.division_eq`: the division map is
  $`\varphi^{-1} \circ \psi`.
* {forward}`TauCeti.OrthonormalFrameBundle.continuous_trivialFrame`: the identity frames
  {forward}`TauCeti.OrthonormalFrameBundle.trivialFrame` form a continuous global section of the
  frame bundle of a trivial bundle.

## References

* D. Husemoller, _Fibre Bundles_, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 4 (principal bundles) and Chapter 5, §§4–5 (the principal bundle of orthonormal
  frames).
* S. Kobayashi, K. Nomizu, _Foundations of Differential Geometry I_, Interscience (1963),
  Chapter I, §5.
-/

public section

noncomputable section

open Bundle Set MulOpposite

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} {F : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

namespace TauCeti.OrthonormalFrameBundle

/-- The fibre over {lean}`b` of the orthonormal frame bundle of {lean}`E` modelled on {lean}`V`, as
a family over the base: the linear isometric equivalences {lean}`V ≃ₗᵢ[𝕜] E b`. The model fibre
{lean}`F` of {lean}`E` determines the topology of the total space
({forward}`TauCeti.OrthonormalFrameBundle.totalSpaceHomeomorph`). -/
@[ext]
structure Fiber (𝕜 : Type*) [RCLike 𝕜] (F : Type*) (E : B → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (b : B) where
  /-- Regard an orthonormal frame of {lean}`E b` as a point of the fibre over {lean}`b`. -/
  ofFrame ::
  /-- The orthonormal frame of {lean}`E b` underlying a point of the fibre over {lean}`b`. -/
  frame : V ≃ₗᵢ[𝕜] E b

namespace Fiber

/-- A point of the fibre is the frame it carries. -/
@[simp]
theorem ofFrame_frame {b : B} (φ : Fiber 𝕜 F E V b) : ofFrame φ.frame = φ :=
  rfl

/-- The frame carried by {lean}`ofFrame φ` is {lean}`φ`. -/
@[simp]
theorem frame_ofFrame {b : B} (φ : V ≃ₗᵢ[𝕜] E b) : (ofFrame φ : Fiber 𝕜 F E V b).frame = φ :=
  rfl

variable [CompleteSpace V]

/-- The right action of the unitary group {lean}`unitary (V →L[𝕜] V)` on the frames of a fibre by
precomposition: $`\operatorname{op} g` carries the frame $`\varphi` to $`\varphi \circ g`. -/
instance instSMul (b : B) : SMul (unitary (V →L[𝕜] V))ᵐᵒᵖ (Fiber 𝕜 F E V b) where
  smul g φ := ofFrame ((Unitary.linearIsometryEquiv g.unop).trans φ.frame)

/-- The right precomposition action of {lean}`unitary (V →L[𝕜] V)` on {lean}`Fiber 𝕜 F E V b` is a
monoid action. -/
instance instMulAction (b : B) : MulAction (unitary (V →L[𝕜] V))ᵐᵒᵖ (Fiber 𝕜 F E V b) where
  -- By the definition of `smul`, both sides of each action law are points `ofFrame _`, so
  -- `congrArg ofFrame` reduces the law to an identity of linear isometric equivalences. In
  -- `mul_smul`, the frame of `h • φ` is by definition the composite that `trans_assoc` expects.
  one_smul φ := congrArg ofFrame <| by
    rw [unop_one, map_one, LinearIsometryEquiv.one_def, LinearIsometryEquiv.refl_trans]
  mul_smul g h φ := congrArg ofFrame <| by
    rw [unop_mul, map_mul, LinearIsometryEquiv.mul_def]
    exact LinearIsometryEquiv.trans_assoc _ _ _

/-- The action precomposes the frame with the unitary transformation. -/
@[simp]
theorem frame_smul_apply {b : B} (g : (unitary (V →L[𝕜] V))ᵐᵒᵖ) (φ : Fiber 𝕜 F E V b) (v : V) :
    (g • φ).frame v = φ.frame ((g.unop : V →L[𝕜] V) v) :=
  rfl

/-- The action reads a vector back through the adjoint $`g^\star = g^{-1}` of the unitary
transformation. -/
@[simp]
theorem frame_smul_symm_apply {b : B} (g : (unitary (V →L[𝕜] V))ᵐᵒᵖ) (φ : Fiber 𝕜 F E V b)
    (w : E b) : (g • φ).frame.symm w = star (g.unop : V →L[𝕜] V) (φ.frame.symm w) := by
  rw [LinearIsometryEquiv.symm_apply_eq, frame_smul_apply, ← mul_apply_eq_comp,
    Unitary.mul_star_self_of_mem g.unop.prop, one_apply_eq_self,
    LinearIsometryEquiv.apply_symm_apply]

end Fiber

section TotalSpace

variable [CompleteSpace V]

/-- The total space of {lean}`Fiber 𝕜 F E V` is the type {lean}`OrthonormalFrameBundle 𝕜 F E V` of
pairs of a base point and a frame. -/
def totalSpaceEquiv :
    TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) ≃ OrthonormalFrameBundle 𝕜 F E V where
  toFun p := ⟨p.proj, p.snd.frame⟩
  invFun p := ⟨p.proj, .ofFrame p.frame⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of the total space with the frame bundle sends a point of the fibre over
$`b` to the pair of $`b` and its frame. -/
@[simp]
theorem totalSpaceEquiv_apply (p : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :
    totalSpaceEquiv p = ⟨p.proj, p.snd.frame⟩ :=
  (rfl)

theorem proj_totalSpaceEquiv (p : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :
    (totalSpaceEquiv p).proj = p.proj :=
  (rfl)

@[simp]
theorem totalSpaceEquiv_symm_apply (p : OrthonormalFrameBundle 𝕜 F E V) :
    totalSpaceEquiv.symm p =
      (⟨p.proj, .ofFrame p.frame⟩ : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :=
  (rfl)

/-- The identification of the total space with the frame bundle intertwines the right actions of
the unitary group. -/
theorem totalSpaceEquiv_smul (g : (unitary (V →L[𝕜] V))ᵐᵒᵖ)
    (p : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :
    totalSpaceEquiv (g • p) = g • totalSpaceEquiv p :=
  (rfl)

/-- The inverse identification of the frame bundle with the total space intertwines the right
actions of the unitary group. -/
theorem totalSpaceEquiv_symm_smul (g : (unitary (V →L[𝕜] V))ᵐᵒᵖ)
    (p : OrthonormalFrameBundle 𝕜 F E V) :
    totalSpaceEquiv.symm (g • p) =
      (g • totalSpaceEquiv.symm p : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :=
  (rfl)

variable [TopologicalSpace (TotalSpace F E)]

/-- The topology on the total space of {lean}`Fiber 𝕜 F E V` making {name}`totalSpaceEquiv` a
homeomorphism onto the orthonormal frame bundle with its topology of pointwise convergence of
frames. -/
instance instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :=
  .induced totalSpaceEquiv inferInstance

/-- Each fibre of {lean}`Fiber 𝕜 F E V` carries the subspace topology of the total space. -/
instance instTopologicalSpaceFiber (b : B) : TopologicalSpace (Fiber 𝕜 F E V b) :=
  .induced (TotalSpace.mk (F := unitary (V →L[𝕜] V)) b) inferInstance

/-- The total space of {lean}`Fiber 𝕜 F E V` is homeomorphic to the orthonormal frame bundle
{lean}`OrthonormalFrameBundle 𝕜 F E V`. -/
def totalSpaceHomeomorph :
    TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) ≃ₜ OrthonormalFrameBundle 𝕜 F E V :=
  totalSpaceEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

@[simp]
theorem coe_totalSpaceHomeomorph :
    ⇑(totalSpaceHomeomorph : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) ≃ₜ _) =
      totalSpaceEquiv :=
  (rfl)

@[simp]
theorem coe_totalSpaceHomeomorph_symm :
    ⇑(totalSpaceHomeomorph : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) ≃ₜ _).symm =
      totalSpaceEquiv.symm :=
  (rfl)

end TotalSpace

end TauCeti.OrthonormalFrameBundle

namespace Bundle.Trivialization

open TauCeti TauCeti.OrthonormalFrameBundle

variable [CompleteSpace V] [TopologicalSpace (TotalSpace F E)] [TopologicalSpace B]

/-- A trivialization of the orthonormal frame bundle, as a trivialization of {lean}`Fiber 𝕜 F E V`:
it reads a frame $`\varphi` of $`E(b)` as $`t \langle b, \varphi\rangle`. -/
def orthonormalFrameBundleFiber
    (t : Trivialization (unitary (V →L[𝕜] V)) (proj : OrthonormalFrameBundle 𝕜 F E V → B)) :
    Trivialization (unitary (V →L[𝕜] V)) (π (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :=
  t.compHomeomorph totalSpaceHomeomorph

variable (t : Trivialization (unitary (V →L[𝕜] V)) (proj : OrthonormalFrameBundle 𝕜 F E V → B))

@[simp]
theorem orthonormalFrameBundleFiber_apply
    (p : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :
    orthonormalFrameBundleFiber t p = t (totalSpaceEquiv p) :=
  (rfl)

@[simp]
theorem orthonormalFrameBundleFiber_symm_apply (q : B × unitary (V →L[𝕜] V)) :
    (orthonormalFrameBundleFiber t).toOpenPartialHomeomorph.symm q =
      totalSpaceEquiv.symm (t.toOpenPartialHomeomorph.symm q) :=
  (rfl)

@[simp]
theorem baseSet_orthonormalFrameBundleFiber : (orthonormalFrameBundleFiber t).baseSet = t.baseSet :=
  (rfl)

/-- A trivialization of the frame bundle gives an equivariant trivialization of
{lean}`Fiber 𝕜 F E V` exactly when, over its base set, it intertwines the right action of the
unitary group on frames with right multiplication on the fibre coordinate. -/
theorem isEquivariant_orthonormalFrameBundleFiber_iff :
    (orthonormalFrameBundleFiber t).IsEquivariant ↔
      ∀ p : OrthonormalFrameBundle 𝕜 F E V, p.proj ∈ t.baseSet →
        ∀ g : unitary (V →L[𝕜] V), (t (op g • p)).2 = (t p).2 * g :=
  isEquivariant_iff_of_equiv (orthonormalFrameBundleFiber t) t totalSpaceEquiv
    (baseSet_orthonormalFrameBundleFiber t) proj_totalSpaceEquiv
    (orthonormalFrameBundleFiber_apply t) fun g p ↦ totalSpaceEquiv_smul (op g) p

/-- The Gram–Schmidt trivialization of the frame bundle over a linear trivialization of {lean}`E`
gives an equivariant trivialization of {lean}`Fiber 𝕜 F E V`. -/
instance isEquivariant_orthonormalFrameBundleFiber_orthonormalFrameBundle [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
    [FiniteDimensional 𝕜 V] (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {ι : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (c : Module.Basis ι 𝕜 F)
    (b : OrthonormalBasis ι 𝕜 V) :
    (orthonormalFrameBundleFiber (e.orthonormalFrameBundle c b)).IsEquivariant :=
  (isEquivariant_orthonormalFrameBundleFiber_iff _).2 fun p _ g ↦
    congrArg Prod.snd (e.orthonormalFrameBundle_smul c b g p)

end Bundle.Trivialization

namespace TauCeti.OrthonormalFrameBundle

section Principal

variable [CompleteSpace V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]

variable (𝕜 F E V) in
/-- The preferred trivialization of {lean}`Fiber 𝕜 F E V` at {lean}`x`: the Gram–Schmidt
trivialization of the frame bundle over the preferred trivialization of {lean}`E` at {lean}`x`, for
the standard orthonormal basis of {lean}`V` and a basis of {lean}`F` indexed alike. -/
def trivializationAtFiber (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (x : B) :
    Trivialization (unitary (V →L[𝕜] V)) (π (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :=
  ((trivializationAt F E x).orthonormalFrameBundle
    (Module.finBasisOfFinrankEq 𝕜 F h.symm) (stdOrthonormalBasis 𝕜 V)).orthonormalFrameBundleFiber

/-- The preferred trivialization of {lean}`Fiber 𝕜 F E V` at {lean}`x` transports the Gram–Schmidt
trivialization of the frame bundle over the preferred trivialization of {lean}`E` at {lean}`x`. -/
theorem trivializationAtFiber_def (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (x : B) :
    trivializationAtFiber 𝕜 F E V h x =
      ((trivializationAt F E x).orthonormalFrameBundle (Module.finBasisOfFinrankEq 𝕜 F h.symm)
        (stdOrthonormalBasis 𝕜 V)).orthonormalFrameBundleFiber :=
  (rfl)

@[simp]
theorem trivializationAtFiber_apply (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (x : B)
    (p : TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)) :
    trivializationAtFiber 𝕜 F E V h x p = (trivializationAt F E x).orthonormalFrameBundle
      (Module.finBasisOfFinrankEq 𝕜 F h.symm) (stdOrthonormalBasis 𝕜 V) (totalSpaceEquiv p) :=
  (rfl)

@[simp]
theorem trivializationAtFiber_symm_apply (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (x : B)
    (q : B × unitary (V →L[𝕜] V)) :
    (trivializationAtFiber 𝕜 F E V h x).toOpenPartialHomeomorph.symm q =
      totalSpaceEquiv.symm (((trivializationAt F E x).orthonormalFrameBundle
        (Module.finBasisOfFinrankEq 𝕜 F h.symm)
        (stdOrthonormalBasis 𝕜 V)).toOpenPartialHomeomorph.symm q) :=
  (rfl)

@[simp]
theorem baseSet_trivializationAtFiber (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (x : B) :
    (trivializationAtFiber 𝕜 F E V h x).baseSet = (trivializationAt F E x).baseSet :=
  Trivialization.baseSet_orthonormalFrameBundle _ _ _

instance isEquivariant_trivializationAtFiber (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F)
    (x : B) : (trivializationAtFiber 𝕜 F E V h x).IsEquivariant :=
  Trivialization.isEquivariant_orthonormalFrameBundleFiber_orthonormalFrameBundle _ _ _

variable [hV : Fact (Module.finrank 𝕜 V = Module.finrank 𝕜 F)]

/-- When {lean}`V` has the dimension of the finite-dimensional model fibre {lean}`F`, the
orthonormal frames {lean}`Fiber 𝕜 F E V` form a fibre bundle with fibre the unitary group of
{lean}`V`. Its atlas consists of the Gram–Schmidt trivializations over the trivializations in the
atlas of {lean}`E`, for all bases of {lean}`F` and orthonormal bases of {lean}`V` indexed by
{lean}`Fin (Module.finrank 𝕜 V)`, and its preferred trivialization at $`x` is
{name}`trivializationAtFiber`, the one over the preferred trivialization of {lean}`E` at $`x`. -/
instance instFiberBundleFiber : FiberBundle (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) where
  totalSpaceMk_isInducing' _ := ⟨rfl⟩
  trivializationAtlas' :=
    {t | ∃ (e : Trivialization F (π F E)) (_ : MemTrivializationAtlas e)
      (c : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 F)
      (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V),
      t = (e.orthonormalFrameBundle c b).orthonormalFrameBundleFiber}
  trivializationAt' := trivializationAtFiber 𝕜 F E V hV.out
  mem_baseSet_trivializationAt' x :=
    (baseSet_trivializationAtFiber (E := E) hV.out x).symm ▸ mem_baseSet_trivializationAt F E x
  trivialization_mem_atlas' x :=
    ⟨trivializationAt F E x, inferInstance, _, _, trivializationAtFiber_def hV.out x⟩

theorem trivializationAt_fiber (x : B) :
    trivializationAt (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) x =
      trivializationAtFiber 𝕜 F E V hV.out x :=
  rfl

/-- The preferred trivialization of {lean}`Fiber 𝕜 F E V` at {lean}`x` has the base set of the
preferred trivialization of {lean}`E` at {lean}`x`. -/
@[simp]
theorem baseSet_trivializationAt_fiber (x : B) :
    (trivializationAt (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) x).baseSet =
      (trivializationAt F E x).baseSet :=
  baseSet_trivializationAtFiber hV.out x

/-- When {lean}`V` has the dimension of the finite-dimensional model fibre {lean}`F`, the
orthonormal frames {lean}`Fiber 𝕜 F E V` form a principal bundle with structure group the unitary
group of {lean}`V`, acting on the right by precomposition. -/
instance instPrincipalBundleFiber : PrincipalBundle (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V) where
  isEquivariant_trivialization' _ ht := by
    obtain ⟨e, _, c, b, rfl⟩ := ht.out
    infer_instance

variable (F) in
/-- The Gram–Schmidt frame at {lean}`y` of the preferred trivialization of {lean}`E` at {lean}`b`,
for the bases used by {name}`TauCeti.OrthonormalFrameBundle.trivializationAtFiber`: the frame in
which the preferred trivialization of {lean}`Fiber 𝕜 F E V` at {lean}`b` reads frames over its base
set. -/
abbrev chartFrame (b y : B) : V ≃ₗᵢ[𝕜] E y :=
  (trivializationAt F E b).orthonormalFrameAt (Module.finBasisOfFinrankEq 𝕜 F hV.out.symm)
    (stdOrthonormalBasis 𝕜 V) y

end Principal

section Division

variable [CompleteSpace V] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V))]
  [∀ b, TopologicalSpace (Fiber 𝕜 F E V b)] [FiberBundle (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)]
  [PrincipalBundle (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V)]

/-- For any principal bundle structure on the orthonormal frames, such as
{name}`TauCeti.OrthonormalFrameBundle.instPrincipalBundleFiber`, the division map sends two frames
$`\varphi, \psi` of {lean}`E b` to the unitary transformation $`\varphi^{-1} \circ \psi` of
{lean}`V` ({name}`TauCeti.OrthonormalFrameBundle.frameDivision`). -/
theorem division_eq {b : B} (φ ψ : Fiber 𝕜 F E V b) :
    PrincipalBundle.division (unitary (V →L[𝕜] V)) φ ψ = frameDivision φ.frame ψ.frame := by
  refine PrincipalBundle.division_eq_iff.2 (Fiber.ext ?_)
  ext v
  simp

end Division

section Trivial

variable (B) in
/-- The identity frame of the trivial bundle $`B \times V` at each point. -/
def trivialFrame (b : B) : Fiber 𝕜 V (Trivial B V) V b :=
  .ofFrame (LinearIsometryEquiv.refl 𝕜 V)

/-- The identity frame of the trivial bundle is the identity of {lean}`V`. -/
@[simp]
theorem frame_trivialFrame (b : B) : (trivialFrame B b : Fiber 𝕜 V (Trivial B V) V b).frame =
    LinearIsometryEquiv.refl 𝕜 V :=
  (rfl)

variable [CompleteSpace V] [TopologicalSpace B]

/-- The identity frames form a continuous global section of the frame bundle of $`B \times V`. -/
theorem continuous_trivialFrame :
    Continuous fun b ↦
      TotalSpace.mk' (unitary (V →L[𝕜] V)) b (trivialFrame (𝕜 := 𝕜) (V := V) B b) :=
  totalSpaceHomeomorph.comp_continuous_iff.1 <|
    OrthonormalFrameBundle.continuous_iff.2 fun v ↦ by
      have h : Continuous fun x : B ↦ (Trivial.homeomorphProd B V).symm (x, v) :=
        (Trivial.homeomorphProd B V).symm.continuous.comp (continuous_id.prodMk continuous_const)
      refine h.congr fun x ↦ ?_
      rw [Function.comp_apply, coe_totalSpaceHomeomorph, totalSpaceEquiv_apply,
        Homeomorph.symm_apply_eq]
      simp

end Trivial

end TauCeti.OrthonormalFrameBundle

namespace Bundle.Trivialization

open TauCeti TauCeti.OrthonormalFrameBundle

variable [CompleteSpace V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]
  [Fact (Module.finrank 𝕜 V = Module.finrank 𝕜 F)]

/-- A trivialization belongs to the atlas of the orthonormal frame bundle {lean}`Fiber 𝕜 F E V`
exactly when it is the Gram–Schmidt trivialization over a trivialization in the atlas of {lean}`E`.
-/
theorem memTrivializationAtlas_orthonormalFrameBundleFiber_iff
    (t : Trivialization (unitary (V →L[𝕜] V)) (π (unitary (V →L[𝕜] V)) (Fiber 𝕜 F E V))) :
    MemTrivializationAtlas t ↔
      ∃ (e : Trivialization F (π F E)) (_ : MemTrivializationAtlas e)
        (c : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 F)
        (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V),
        t = (e.orthonormalFrameBundle c b).orthonormalFrameBundleFiber :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- The Gram–Schmidt trivialization of {lean}`Fiber 𝕜 F E V` over a trivialization in the atlas of
{lean}`E` belongs to the atlas of the orthonormal frame bundle. -/
instance memTrivializationAtlas_orthonormalFrameBundleFiber_orthonormalFrameBundle
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (c : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 F)
    (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V) :
    MemTrivializationAtlas (e.orthonormalFrameBundle c b).orthonormalFrameBundleFiber :=
  ⟨⟨e, inferInstance, c, b, rfl⟩⟩

end Bundle.Trivialization
