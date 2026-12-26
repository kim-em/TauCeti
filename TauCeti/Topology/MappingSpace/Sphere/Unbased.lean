/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
public import TauCeti.Topology.Homotopy.Quotient
public import TauCeti.Topology.MappingSpace.Sphere.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Path components of unbased mapping spaces out of spheres

For $`k \ge 1`, the path components of the unbased mapping space
$`\operatorname{Map}(S^k, X) = C(S^k, X)`, with the compact-open topology, are the free homotopy
classes of maps $`S^k \to X`. For a point $`x` of $`X`, reading a generalized loop at $`x` as a
based map out of the sphere ({name}`TauCeti.basedMapSphereHomeomorph`) identifies the free homotopy
classes of maps sending the basepoint into the path component of $`x` with the orbits of the action
of $`\pi_1(X, x)` on $`\pi_k(X, x)` ({name}`TauCeti.homotopyGroupMulAction`). So for path-connected
$`X`

$`\pi_0 \operatorname{Map}(S^k, X) \simeq \pi_k(X, x) / \pi_1(X, x)`,

and when $`X` is simply connected the action is trivial and the unbased mapping space has the same
path components as the based one,
$`\pi_0 \operatorname{Map}(S^k, X) \simeq \pi_k(X, x) \simeq \pi_0 \operatorname{Map}_*(S^k, X)`.
For instance $`\pi_0 \operatorname{Map}(S^n, S^n) \simeq \mathbb{Z}` for $`n \ge 2`, in particular
$`\pi_0 \operatorname{Map}(S^2, S^2) \simeq \mathbb{Z}`, by the degree.

The comparison rests on one fact
({forward}`TauCeti.joined_val_iff_exists_homotopyAlong_basedMapSphereHomeomorph`): two based maps
$`f : (S^k, s_0) \to (X, x)` and $`g : (S^k, s_0) \to (X, y)` are joined by a path in
$`\operatorname{Map}(S^k, X)` exactly when some homotopy of their generalized loops traces a path
from $`x` to $`y` on the cube boundary ({name}`TauCeti.GenLoop.HomotopyAlong`). A path in
$`\operatorname{Map}(S^k, X)` is a homotopy $`I \times S^k \to X`, read on the cube through the
collapse $`I^k \to S^k`; conversely a homotopy along a path descends through the collapse, which is
a quotient map ({name}`Topology.IsQuotientMap.liftHomotopy`). The orbits of the action of
$`\pi_1(X, x)` are exactly the classes joined by such homotopies along loops at $`x`
({name}`TauCeti.homotopyGroup_mem_orbit_iff_exists_homotopyAlong`), and every map whose basepoint is
joined to $`x` by a path $`\chi` is joined in $`\operatorname{Map}(S^k, X)` to the transport of its
generalized loop along $`\chi` ({name}`TauCeti.GenLoop.collarHomotopyAlong`).

For $`k = 1` the same comparison, with conjugacy classes of $`\pi_1(X, x)` in place of the orbits,
is
{name (scope := "TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop")}`TauCeti.conjClassesEquivFreeLoopComponents`.

## Main declarations

* {forward}`TauCeti.joined_val_iff_exists_homotopyAlong_basedMapSphereHomeomorph`: based maps out of
  $`S^k` are joined in the unbased mapping space exactly when their generalized loops are
  homotopic along a path.
* {forward}`TauCeti.sphereMapComponent`: the map $`\pi_k(X, x) \to \pi_0 \operatorname{Map}(S^k, X)`
  forgetting the basepoint, with {forward}`TauCeti.sphereMapComponent_eq_iff`: two classes have the
  same image exactly when they lie in one orbit of $`\pi_1(X, x)`.
* {forward}`TauCeti.sphereMapComponentOfOrbit`: the injective map
  $`\pi_k(X, x) / \pi_1(X, x) \to \pi_0 \operatorname{Map}(S^k, X)`, whose range is the set of
  components of maps sending the basepoint into the path component of $`x`
  ({forward}`TauCeti.range_sphereMapComponentOfOrbit`).
* {forward}`TauCeti.orbitEquivSphereMapComponents`:
  $`\pi_k(X, x) / \pi_1(X, x) \simeq \pi_0 \operatorname{Map}(S^k, X)` for path-connected $`X`.
* {forward}`TauCeti.sphereMapComponentsEquivSigma`:
  $`\pi_0 \operatorname{Map}(S^k, X) \simeq \Sigma c, \pi_k(X, b_c) / \pi_1(X, b_c)` for any $`X`,
  given a basepoint $`b_c` in each path component $`c`.
* {forward}`TauCeti.homotopyGroupEquivSphereMapComponents`:
  $`\pi_k(X, x) \simeq \pi_0 \operatorname{Map}(S^k, X)` for simply connected $`X`, and
  {forward}`TauCeti.zerothHomotopyBasedMapEquivSphereMap`: forgetting the basepoint is then a
  bijection $`\pi_0 \operatorname{Map}_*(S^k, X) \simeq \pi_0 \operatorname{Map}(S^k, X)`.
* {forward}`TauCeti.zerothHomotopySphereSelfMapEquivInt`:
  $`\pi_0 \operatorname{Map}(S^n, S^n) \simeq \mathbb{Z}` for $`n \ge 2`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.A (basepoints and
  homotopy): for path-connected $`X` the basepoint-free homotopy classes of maps $`S^n \to X` are
  the orbits of the action of $`\pi_1(X, x)` on $`\pi_n(X, x)`.
-/

public section

noncomputable section

open Metric Topology Topology.Homotopy
open scoped unitInterval

namespace TauCeti

variable (k : ℕ) [NeZero k] {X : Type*} [TopologicalSpace X]
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-! ### Paths of unbased maps are homotopies along paths -/

variable {k s₀} in
/-- *Based maps out of the sphere are joined in the unbased mapping space exactly when their
generalized loops are homotopic along a path.* For based maps $`f : (S^k, s_0) \to (X, x)` and
$`g : (S^k, s_0) \to (X, y)`, a path from {lean}`f` to {lean}`g` in $`\operatorname{Map}(S^k, X)` is
a free homotopy, and its value at the basepoint {lean}`s₀` is a path $`\gamma` from {lean}`x` to
{lean}`y`; read on the cube through the collapse $`I^k \to S^k`, it is a homotopy between the
generalized loops of {lean}`f` and {lean}`g` tracing $`\gamma` on the cube boundary. -/
theorem joined_val_iff_exists_homotopyAlong_basedMapSphereHomeomorph {x y : X}
    {f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x}
    {g : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ y} :
    Joined f.val g.val ↔ ∃ γ : Path x y, Nonempty (GenLoop.HomotopyAlong γ
      (basedMapSphereHomeomorph k x s₀ f) (basedMapSphereHomeomorph k y s₀ g)) := by
  constructor
  · rintro ⟨P⟩
    refine ⟨(P.map (continuous_eval_const s₀)).cast f.property.symm g.property.symm, ⟨?_⟩⟩
    exact
      { toFun tz := P tz.1 (sphereCollapse k s₀ tz.2)
        continuous_toFun := by fun_prop
        map_zero_left z := by simp
        map_one_left z := by simp
        map_boundary t z hz :=
          congrArg (P t) ((sphereCollapse_eq_basepoint_iff k s₀ z).2 hz) }
  · rintro ⟨γ, ⟨h⟩⟩
    have hq : Topology.IsQuotientMap (sphereCollapse k s₀) :=
      (sphereCollapse k s₀).continuous.isProperMap.isClosedMap.isQuotientMap
        (sphereCollapse k s₀).continuous (sphereCollapse_surjective k s₀)
    -- the homotopy along `γ` is constant on the fibres of the collapse, which meet the cube
    -- boundary only where the homotopy traces `γ`, so it descends to a homotopy `f ≃ g`
    let H := hq.liftHomotopy h.toHomotopy
      (fun t z z' he ↦ by
        rcases eq_or_mem_boundary_of_sphereCollapse_eq k s₀ he with rfl | ⟨hz, hz'⟩
        · rfl
        · exact (h.map_boundary t z hz).trans (h.map_boundary t z' hz').symm)
      (fun z ↦ (basedMapSphereHomeomorph_apply k x s₀ f z).symm)
      (fun z ↦ (basedMapSphereHomeomorph_apply k y s₀ g z).symm)
    -- the curried homotopy is a path from `f` to `g`
    exact ⟨⟨H.curry, by ext; simp, by ext; simp⟩⟩

variable {k s₀} in
/-- A map out of the sphere whose basepoint is joined to {lean}`x` is joined in
$`\operatorname{Map}(S^k, X)` to a map sending the basepoint to {lean}`x`: the transport along the
path of its generalized loop. -/
theorem exists_basedMap_joined_val {x : X}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) (hf : Joined (f s₀) x) :
    ∃ g : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x, Joined f g.val := by
  let f' : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ (f s₀) := ⟨f, rfl⟩
  refine ⟨(basedMapSphereHomeomorph k x s₀).symm
    (GenLoop.transport hf.somePath (basedMapSphereHomeomorph k (f s₀) s₀ f')), ?_⟩
  refine (joined_val_iff_exists_homotopyAlong_basedMapSphereHomeomorph (f := f')).2
    ⟨hf.somePath, ⟨?_⟩⟩
  rw [Homeomorph.apply_symm_apply]
  exact GenLoop.collarHomotopyAlong hf.somePath _

/-! ### Homotopy classes of based maps as unbased components -/

variable (x : X)

/-- The path component of the unbased mapping space $`\operatorname{Map}(S^k, X)` containing the
based maps of a homotopy class in $`\pi_k(X, x)`: forgetting the basepoint on path components. Two
classes have the same image exactly when they lie in one orbit of $`\pi_1(X, x)`
({forward}`TauCeti.sphereMapComponent_eq_iff`).
-/
def sphereMapComponent :
    HomotopyGroup (Fin k) X x →
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
  Quotient.lift (fun p ↦ .mk ((basedMapSphereHomeomorph k x s₀).symm p).val) fun p q h ↦ by
    obtain ⟨K⟩ := h
    refine Quotient.sound (joined_val_iff_exists_homotopyAlong_basedMapSphereHomeomorph.2
      ⟨Path.refl x, ?_⟩)
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact ⟨GenLoop.HomotopyAlong.ofHomotopyRel K⟩

/-- The class of a generalized loop {lean}`p` goes to the path component of the based map
{lean}`(basedMapSphereHomeomorph k x s₀).symm p`, read as an unbased map. -/
@[simp]
theorem sphereMapComponent_mk (p : Ω^ (Fin k) X x) :
    sphereMapComponent k s₀ x ⟦p⟧ = .mk ((basedMapSphereHomeomorph k x s₀).symm p).val :=
  (rfl)

/-- Through $`\pi_0 \operatorname{Map}_*(S^k, X) \simeq \pi_k(X, x)`, {name}`sphereMapComponent`
sends the path component of a based map to the path component of the underlying unbased map. -/
theorem sphereMapComponent_zerothHomotopyBasedMapSphereEquiv_mk
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    sphereMapComponent k s₀ x (zerothHomotopyBasedMapSphereEquiv k x s₀ (.mk f)) = .mk f.val := by
  rw [zerothHomotopyBasedMapSphereEquiv_mk, sphereMapComponent_mk, Homeomorph.symm_apply_apply]

variable {k s₀ x} in
/-- *Free homotopy classes of based maps are the orbits of $`\pi_1(X, x)`.* Two classes of
$`\pi_k(X, x)` give the same path component of $`\operatorname{Map}(S^k, X)` exactly when they lie
in one orbit of the action of the fundamental group. -/
theorem sphereMapComponent_eq_iff {a b : HomotopyGroup (Fin k) X x} :
    sphereMapComponent k s₀ x a = sphereMapComponent k s₀ x b ↔
      b ∈ MulAction.orbit (FundamentalGroup X x) a := by
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  rw [sphereMapComponent_mk, sphereMapComponent_mk,
    homotopyGroup_mem_orbit_iff_exists_homotopyAlong rfl rfl]
  refine ZerothHomotopy.mk_eq_mk_iff.trans ?_
  rw [joined_val_iff_exists_homotopyAlong_basedMapSphereHomeomorph]
  simp

/-- The path component of $`\operatorname{Map}(S^k, X)` of the free homotopy class of based maps
with a given orbit of $`\pi_1(X, x)` in $`\pi_k(X, x)`. It is injective
({forward}`TauCeti.injective_sphereMapComponentOfOrbit`), and for path-connected {lean}`X` a
bijection ({forward}`TauCeti.orbitEquivSphereMapComponents`). -/
def sphereMapComponentOfOrbit :
    MulAction.orbitRel.Quotient (FundamentalGroup X x) (HomotopyGroup (Fin k) X x) →
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
  Quotient.lift (sphereMapComponent k s₀ x) fun _ _ h ↦
    (sphereMapComponent_eq_iff.2 (MulAction.orbitRel_apply.1 h)).symm

/-- The orbit of a class {lean}`a` goes to the path component {lean}`sphereMapComponent k s₀ x a`.
-/
@[simp]
theorem sphereMapComponentOfOrbit_mk (a : HomotopyGroup (Fin k) X x) :
    sphereMapComponentOfOrbit k s₀ x (Quotient.mk _ a) = sphereMapComponent k s₀ x a :=
  (rfl)

/-- Free homotopy classes determine orbits: distinct orbits of $`\pi_1(X, x)` on $`\pi_k(X, x)` give
distinct path components of $`\operatorname{Map}(S^k, X)`. -/
theorem injective_sphereMapComponentOfOrbit :
    Function.Injective (sphereMapComponentOfOrbit k s₀ x) := by
  intro a b h
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  exact Quotient.sound (MulAction.orbitRel_apply.2 (sphereMapComponent_eq_iff.1 h.symm))

variable (X) in
/-- The path component of the basepoints of the maps in a path component of
$`\operatorname{Map}(S^k, X)`: evaluation at the basepoint {lean}`s₀` on path components. -/
def sphereMapComponentBase :
    ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) → ZerothHomotopy X :=
  Quotient.map (fun f ↦ f s₀) fun _ _ h ↦ h.map (continuous_eval_const s₀)

omit [NeZero k] in
@[simp]
theorem sphereMapComponentBase_mk (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) :
    sphereMapComponentBase k X s₀ (.mk f) = .mk (f s₀) :=
  (rfl)

@[simp]
theorem sphereMapComponentBase_sphereMapComponent (a : HomotopyGroup (Fin k) X x) :
    sphereMapComponentBase k X s₀ (sphereMapComponent k s₀ x a) = .mk x := by
  induction a using Quotient.inductionOn with | h p => ?_
  rw [sphereMapComponent_mk, sphereMapComponentBase_mk]
  exact congrArg ZerothHomotopy.mk ((basedMapSphereHomeomorph k x s₀).symm p).property

/-- The free homotopy classes of based maps at {lean}`x` are the path components of
$`\operatorname{Map}(S^k, X)` whose maps send the basepoint into the path component of {lean}`x`. -/
theorem range_sphereMapComponentOfOrbit :
    Set.range (sphereMapComponentOfOrbit k s₀ x) =
      sphereMapComponentBase k X s₀ ⁻¹' {ZerothHomotopy.mk x} := by
  refine Set.Subset.antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨a, rfl⟩
    induction a using Quotient.inductionOn with | h a => ?_
    exact sphereMapComponentBase_sphereMapComponent k s₀ x a
  · obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective c
    rw [Set.mem_preimage, sphereMapComponentBase_mk, Set.mem_singleton_iff] at hc
    obtain ⟨g, hg⟩ := exists_basedMap_joined_val f (ZerothHomotopy.mk_eq_mk_iff.1 hc)
    refine ⟨Quotient.mk _ (zerothHomotopyBasedMapSphereEquiv k x s₀ (.mk g)), ?_⟩
    rw [sphereMapComponentOfOrbit_mk, sphereMapComponent_zerothHomotopyBasedMapSphereEquiv_mk]
    exact (ZerothHomotopy.mk_eq_mk_iff.2 hg).symm

/-! ### Path-connected and simply connected targets -/

/-- *The path components of $`\operatorname{Map}(S^k, X)` for path-connected {lean}`X` are the
orbits of $`\pi_1(X, x)` on $`\pi_k(X, x)`:*
$`\pi_k(X, x) / \pi_1(X, x) \simeq \pi_0 \operatorname{Map}(S^k, X)`, sending the orbit of the class
of a based map to the path component of the underlying unbased map. -/
def orbitEquivSphereMapComponents [PathConnectedSpace X] :
    MulAction.orbitRel.Quotient (FundamentalGroup X x) (HomotopyGroup (Fin k) X x) ≃
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
  Equiv.ofBijective (sphereMapComponentOfOrbit k s₀ x)
    ⟨injective_sphereMapComponentOfOrbit k s₀ x, fun c ↦ by
      have hc : c ∈ Set.range (sphereMapComponentOfOrbit k s₀ x) := by
        rw [range_sphereMapComponentOfOrbit, Set.mem_preimage, Set.mem_singleton_iff]
        exact Subsingleton.elim _ _
      exact Set.mem_range.1 hc⟩

@[simp]
theorem orbitEquivSphereMapComponents_apply [PathConnectedSpace X]
    (a : MulAction.orbitRel.Quotient (FundamentalGroup X x) (HomotopyGroup (Fin k) X x)) :
    orbitEquivSphereMapComponents k s₀ x a = sphereMapComponentOfOrbit k s₀ x a :=
  (rfl)

/-- The inverse of {name}`orbitEquivSphereMapComponents` sends the path component of the underlying
unbased map of a based map {lean}`f` to the orbit of the class of {lean}`f`. -/
@[simp]
theorem orbitEquivSphereMapComponents_symm_mk_val [PathConnectedSpace X]
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    (orbitEquivSphereMapComponents k s₀ x).symm (.mk f.val) =
      Quotient.mk _ (zerothHomotopyBasedMapSphereEquiv k x s₀ (.mk f)) := by
  rw [Equiv.symm_apply_eq, orbitEquivSphereMapComponents_apply, sphereMapComponentOfOrbit_mk,
    sphereMapComponent_zerothHomotopyBasedMapSphereEquiv_mk]

/-- *The path components of $`\operatorname{Map}(S^k, X)` for any space {lean}`X`.* Given a
basepoint $`b_c` in each path component $`c` of {lean}`X`, the path components of
$`\operatorname{Map}(S^k, X)` whose maps send the basepoint into $`c` are the orbits of
$`\pi_1(X, b_c)` on $`\pi_k(X, b_c)`:
$`\pi_0 \operatorname{Map}(S^k, X) \simeq \Sigma c, \pi_k(X, b_c) / \pi_1(X, b_c)`. -/
def sphereMapComponentsEquivSigma (B : PathComponentBasepoints X) :
    ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) ≃
      Σ c : ZerothHomotopy X, MulAction.orbitRel.Quotient (FundamentalGroup X (B.point c))
        (HomotopyGroup (Fin k) X (B.point c)) :=
  (Equiv.sigmaFiberEquiv (sphereMapComponentBase k X s₀)).symm.trans
    (Equiv.sigmaCongrRight fun c ↦
      ((Equiv.ofInjective _ (injective_sphereMapComponentOfOrbit k s₀ (B.point c))).trans
        (Equiv.subtypeEquivRight fun d ↦ by
          rw [range_sphereMapComponentOfOrbit, Set.mem_preimage, Set.mem_singleton_iff,
            B.mk_point])).symm)

@[simp]
theorem sphereMapComponentsEquivSigma_symm_apply (B : PathComponentBasepoints X)
    (p : Σ c : ZerothHomotopy X, MulAction.orbitRel.Quotient (FundamentalGroup X (B.point c))
      (HomotopyGroup (Fin k) X (B.point c))) :
    (sphereMapComponentsEquivSigma k s₀ B).symm p =
      sphereMapComponentOfOrbit k s₀ (B.point p.1) p.2 :=
  (rfl)

@[simp]
theorem sphereMapComponentsEquivSigma_apply_fst (B : PathComponentBasepoints X)
    (c : ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) :
    (sphereMapComponentsEquivSigma k s₀ B c).1 = sphereMapComponentBase k X s₀ c :=
  (rfl)

/-- *For simply connected {lean}`X`, $`\pi_k(X, x)` is the set of path components of
$`\operatorname{Map}(S^k, X)`:* the action of $`\pi_1(X, x)` is trivial, so free and based homotopy
classes of maps $`S^k \to X` agree. -/
def homotopyGroupEquivSphereMapComponents [SimplyConnectedSpace X] :
    HomotopyGroup (Fin k) X x ≃
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
  Equiv.ofBijective (sphereMapComponent k s₀ x)
    ⟨fun a b h ↦ by
      obtain ⟨γ, hγ⟩ := sphereMapComponent_eq_iff.1 h
      rw [← hγ]
      exact (fundamentalGroup_smul_eq_self γ a).symm,
    fun c ↦ by
      obtain ⟨a, ha⟩ := (orbitEquivSphereMapComponents k s₀ x).surjective c
      induction a using Quotient.inductionOn with | h a => ?_
      refine ⟨a, ?_⟩
      rwa [orbitEquivSphereMapComponents_apply, sphereMapComponentOfOrbit_mk] at ha⟩

@[simp]
theorem homotopyGroupEquivSphereMapComponents_apply [SimplyConnectedSpace X]
    (a : HomotopyGroup (Fin k) X x) :
    homotopyGroupEquivSphereMapComponents k s₀ x a = sphereMapComponent k s₀ x a :=
  (rfl)

/-- The inverse of {name}`homotopyGroupEquivSphereMapComponents` sends the path component of the
underlying unbased map of a based map {lean}`f` to the class of {lean}`f`. -/
@[simp]
theorem homotopyGroupEquivSphereMapComponents_symm_mk_val [SimplyConnectedSpace X]
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    (homotopyGroupEquivSphereMapComponents k s₀ x).symm (.mk f.val) =
      zerothHomotopyBasedMapSphereEquiv k x s₀ (.mk f) := by
  rw [Equiv.symm_apply_eq, homotopyGroupEquivSphereMapComponents_apply,
    sphereMapComponent_zerothHomotopyBasedMapSphereEquiv_mk]

/-- *For simply connected {lean}`X`, the unbased mapping space $`\operatorname{Map}(S^k, X)` has the
same path components as the based one:* forgetting the basepoint is a bijection
$`\pi_0 \operatorname{Map}_*(S^k, X) \simeq \pi_0 \operatorname{Map}(S^k, X)`. -/
def zerothHomotopyBasedMapEquivSphereMap [SimplyConnectedSpace X] :
    ZerothHomotopy (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) ≃
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
  (zerothHomotopyBasedMapSphereEquiv k x s₀).trans (homotopyGroupEquivSphereMapComponents k s₀ x)

/-- The bijection {name}`zerothHomotopyBasedMapEquivSphereMap` sends the path component of a based
map to the path component of the underlying unbased map. -/
@[simp]
theorem zerothHomotopyBasedMapEquivSphereMap_mk [SimplyConnectedSpace X]
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    zerothHomotopyBasedMapEquivSphereMap k s₀ x (.mk f) = .mk f.val := by
  rw [zerothHomotopyBasedMapEquivSphereMap, Equiv.trans_apply,
    homotopyGroupEquivSphereMapComponents_apply,
    sphereMapComponent_zerothHomotopyBasedMapSphereEquiv_mk]

/-- The inverse of {name}`zerothHomotopyBasedMapEquivSphereMap` sends the path component of the
underlying unbased map of a based map {lean}`f` to the path component of {lean}`f`. -/
@[simp]
theorem zerothHomotopyBasedMapEquivSphereMap_symm_mk_val [SimplyConnectedSpace X]
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    (zerothHomotopyBasedMapEquivSphereMap k s₀ x).symm (.mk f.val) = .mk f :=
  (Equiv.symm_apply_eq _).2 (zerothHomotopyBasedMapEquivSphereMap_mk k s₀ x f).symm

/-! ### Self-maps of spheres -/

section Sphere

variable (n : ℕ) (b : OrthonormalBasis (Fin (n + 3)) ℝ (EuclideanSpace ℝ (Fin (n + 3))))
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)

/-- *$`\pi_0 \operatorname{Map}(S^m, S^m) \cong \mathbb{Z}` for $`m \ge 2`.* The path components of
the space of all self-maps of the sphere $`S^{n+2} \subseteq \mathbb{R}^{n+3}` are in bijection with
$`\mathbb{Z}`, through the based self-maps
({name}`TauCeti.zerothHomotopyBasedMapSphereSelfEquivInt`), since the sphere is simply connected;
the orthonormal basis {lean}`b` fixes the sign. For $`n = 0` this is
$`\pi_0 \operatorname{Map}(S^2, S^2) \cong \mathbb{Z}`. -/
def zerothHomotopySphereSelfMapEquivInt :
    ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) ≃ ℤ :=
  (zerothHomotopyBasedMapEquivSphereMap (n + 2) s₀ s₀).symm.trans
    (zerothHomotopyBasedMapSphereSelfEquivInt n b s₀)

/-- The integer of the path component of the underlying map of a based self-map {lean}`f` of the
sphere is the integer of the path component of {lean}`f` among based self-maps. -/
@[simp]
theorem zerothHomotopySphereSelfMapEquivInt_mk_val
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) s₀ s₀) :
    zerothHomotopySphereSelfMapEquivInt n b s₀ (.mk f.val) =
      zerothHomotopyBasedMapSphereSelfEquivInt n b s₀ (.mk f) := by
  rw [zerothHomotopySphereSelfMapEquivInt, Equiv.trans_apply,
    zerothHomotopyBasedMapEquivSphereMap_symm_mk_val]

end Sphere

end TauCeti
