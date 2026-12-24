/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Weyl
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical sets of degenerate heights on coadjoint orbits

Let $`T` be a maximal torus of a compact Lie group $`G`, with Lie algebra $`\mathfrak{t}` and Weyl
group $`W = N(T) / T`, let $`B` be an {name}`TauCeti.Lie.Ad`-invariant bilinear form on
$`\mathfrak{g}` with trivial left radical, and let $`O = G / G_{\nu}` be the coadjoint orbit of
$`\nu = B(e(\mu))` for $`\mu \in \mathfrak{t}`, with orbit map $`\Phi`. For $`X \in \mathfrak{t}`
the height $`f_X(x) = \Phi(x)(e(X))` has as critical points the $`x` with $`\Phi(x) = B(e(q))` and
$`[X, q] = 0`. When $`X` is regular these are the finitely many Weyl group points $`[n_w]`
({name}`TauCeti.Lie.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`). This file treats
an arbitrary $`X \in \mathfrak{t}`, for instance $`X = 0` or $`X` on a wall, where the critical set
can have positive dimension.

The adjoint stabilizer $`Z_G(X) = \{k \mid \operatorname{Ad}_k X = X\}` acts on $`O` and preserves
$`f_X`. Every element commuting with $`X` is conjugated into $`\mathfrak{t}` by an element of
$`Z_G(X)` ({name}`TauCeti.Lie.IsMaximalTorus.exists_mem_stabilizer_Ad_mem_lieSubalgebraOfSubgroup`),
so every critical point is carried by $`Z_G(X)` to a Weyl group point. Hence the critical set is the
finite union of the $`Z_G(X)`-orbits of the Weyl group points:

$`\operatorname{Crit}(f_X) = \bigcup_{w \in W} Z_G(X) \cdot [n_w]`

({forward}`TauCeti.Lie.criticalPoints_eq_iUnion_orbit_normalizerQuotientToCoadjointOrbit`). Two of
these orbits agree exactly when the Weyl group elements lie in one double coset $`W_X w W_{\mu}`,
where $`W_X` and $`W_{\mu}` are the stabilizers of $`X` and $`\mu` in $`W`
({forward}`TauCeti.Lie.orbit_normalizerQuotientToCoadjointOrbit_eq_iff`): a conjugacy
$`\operatorname{Ad}_k(w \mu) = w' \mu` by $`k \in Z_G(X)` is realized by an element of $`Z_G(X)`
normalizing $`T` ({name}`TauCeti.Lie.IsMaximalTorus.exists_mem_stabilizer_mem_normalizer_Ad_eq`). So
the $`Z_G(X)`-orbits of critical points are indexed by the double coset space
$`W_X \backslash W / W_{\mu}` ({forward}`TauCeti.Lie.doubleCosetQuotientEquivOrbitCriticalPoints`),
and there are finitely many of them.

For $`X = 0` the stabilizer $`Z_G(X)` is all of $`G`, the height is constant and the whole orbit is
one critical orbit. At the other extreme, for regular $`X` the union is the finite set of Weyl group
points, as in the regular case above. For a connected group $`G` the adjoint stabilizers are
connected
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Stabilizer")}`TauCeti.Lie.isConnected_stabilizer_adjointRepresentation`),
so the critical set is a finite union of connected orbits. When the coadjoint stabilizer of $`\nu`
is $`T`, so that $`O` is the full flag manifold $`G / T`, right translation by elements of $`N(T)`
commutes with $`Z_G(X)`, so any two critical orbits are homeomorphic
({forward}`TauCeti.Lie.nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints`). For
instance, on the full flag manifold of $`U(3)` and $`X = \operatorname{diag}(i, i, 0)`, there are
$`|S_2 \backslash S_3| = 3` such orbits, of the group $`U(2) \times U(1)`.

## Main results

* {forward}`TauCeti.Lie.criticalPoints_eq_iUnion_orbit_normalizerQuotientToCoadjointOrbit`: the
  critical set of $`f_X` is the union of the $`Z_G(X)`-orbits of the Weyl group points.
* {forward}`TauCeti.Lie.orbit_normalizerQuotientToCoadjointOrbit_eq_iff`: two such orbits agree
  exactly when the Weyl group elements lie in one double coset $`W_X \backslash W / W_{\mu}`.
* {forward}`TauCeti.Lie.doubleCosetQuotientEquivOrbitCriticalPoints`: the bijection from
  $`W_X \backslash W / W_{\mu}` onto the set of $`Z_G(X)`-orbits of critical points.
* {forward}`TauCeti.Lie.finite_image_orbit_criticalPoints`: there are finitely many such orbits.
* {forward}`TauCeti.Lie.nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints`: on a full
  flag manifold any two such orbits are homeomorphic.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* J. J. Duistermaat, J. A. C. Kolk and V. S. Varadarajan, *Functions, flows and oscillatory
  integrals on flag manifolds and conjugacy classes in real semisimple Lie groups*, Compositio
  Math. 49 (1983), 309–398, Section 3.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-! ### The critical set as a union of stabilizer orbits -/

/-- *The critical set of a height is a finite union of stabilizer orbits.* Let {lean}`T` be a
maximal torus of a compact Lie group, {lean}`B` an invariant form with trivial left radical, and
{lean}`μ`, {lean}`X` in the Lie algebra $`\mathfrak{t}` of {lean}`T`. The critical points of the
height $`f_X = \langle\cdot, e X\rangle` on the coadjoint orbit of $`B(e(\mu))` are exactly the
points $`k \cdot [n_w]` with $`k` in the adjoint stabilizer $`Z_G(X)` of {lean}`X` and $`w` in the
Weyl group. No regularity of {lean}`X` is assumed. -/
theorem criticalPoints_eq_iUnion_orbit_normalizerQuotientToCoadjointOrbit [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G} (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) =
      ⋃ w : T.normalizerQuotient,
        MulAction.orbit
          ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer X)
          (normalizerQuotientToCoadjointOrbit B hB μ w) := by
  ext x
  induction x using QuotientGroup.induction_on with | H g =>
  rw [mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff hB hsep, Set.mem_iUnion]
  constructor
  · -- Conjugate `Ad_g μ` into `𝔱` by `c ∈ Z_G(X)`: then `[c g]` is a Weyl group point `[n_w]`,
    -- and `[g] = c⁻¹ • [n_w]`.
    intro h
    obtain ⟨c, hc, hcT⟩ := hT.exists_mem_stabilizer_Ad_mem_lieSubalgebraOfSubgroup hX h
    have hmem : ((c * g : G) : G ⧸ _) ∈ Set.range (normalizerQuotientToCoadjointOrbit B hB μ) := by
      rw [range_normalizerQuotientToCoadjointOrbit hT hB μ]
      refine ⟨_, hcT, ?_⟩
      rw [orbitMap_coadjointRepresentation_bilinForm_mk hB, map_mul, mul_apply_eq_comp]
    obtain ⟨w, hw⟩ := hmem
    refine ⟨w, MulAction.mem_orbit_iff.mpr ⟨⟨c, hc⟩⁻¹, ?_⟩⟩
    rw [hw, Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, InvMemClass.coe_inv,
      inv_mul_cancel_left]
  · -- A point `k • [n] = [k n]` has `⁅X, Ad_k (Ad_n μ)⁆ = Ad_k ⁅X, Ad_n μ⁆ = 0`, since `Ad_k X = X`
    -- and `X`, `Ad_n μ` lie in the commutative Lie algebra `𝔱`.
    rintro ⟨w, hw⟩
    obtain ⟨k, hkw⟩ := MulAction.mem_orbit_iff.mp hw
    induction w using QuotientGroup.induction_on with | H n =>
    rw [normalizerQuotientToCoadjointOrbit_mk, Subgroup.smul_def, MulAction.Quotient.smul_mk,
      smul_eq_mul] at hkw
    have hkX := mem_stabilizer_continuousAdjointRepresentation_iff.mp k.property
    rw [← (mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff hB hsep μ X g), ← hkw,
      mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff hB hsep, map_mul,
      mul_apply_eq_comp]
    calc ⁅X, Ad (I := I) (k : G) (Ad (I := I) (n : G) μ)⁆
        = Ad (I := I) (k : G) ⁅X, Ad (I := I) (n : G) μ⁆ := by rw [LieEquiv.map_lie, hkX]
      _ = 0 := by
        rw [lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX
          (Ad_mem_lieSubalgebraOfSubgroup n.property μ.property), map_zero]

/-! ### Indexing the stabilizer orbits by double cosets -/

/-- The adjoint stabilizer $`Z_G(X)` maps a Weyl group point $`[n_w]` to the Weyl group point of
{lean}`v * w` for every {lean}`v` in the stabilizer $`W_X` of {lean}`X` in the Weyl group. -/
private theorem exists_smul_normalizerQuotientToCoadjointOrbit_eq_mul
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule} {v : T.normalizerQuotient}
    (hv : v ∈ (T.weylAdjointRepresentation (I := I)).stabilizer X) (w : T.normalizerQuotient) :
    ∃ k : (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (X : LeftInvariantDerivation I G),
      k • normalizerQuotientToCoadjointOrbit B hB μ w =
        normalizerQuotientToCoadjointOrbit B hB μ (v * w) := by
  induction v using QuotientGroup.induction_on with | H m =>
  induction w using QuotientGroup.induction_on with | H n =>
  have hm : Ad (I := I) (m : G) X = X := by
    rw [← T.coe_weylAdjointRepresentation_mk_apply, Representation.mem_stabilizer.mp hv]
  refine ⟨⟨m, mem_stabilizer_continuousAdjointRepresentation_iff.mpr hm⟩, ?_⟩
  rw [← QuotientGroup.mk_mul, normalizerQuotientToCoadjointOrbit_mk,
    normalizerQuotientToCoadjointOrbit_mk, Subgroup.smul_def, MulAction.Quotient.smul_mk,
    smul_eq_mul, Subgroup.coe_mul]

/-- *Stabilizer orbits of Weyl group points are indexed by double cosets.* Let {lean}`T` be a
maximal torus of a compact Lie group, {lean}`B` an invariant form with trivial left radical, and
{lean}`μ`, {lean}`X` in the Lie algebra $`\mathfrak{t}` of {lean}`T`. The orbits of the Weyl group
points $`[n_w]` and $`[n_w']` of the coadjoint orbit of $`B(e(\mu))` under the adjoint stabilizer
$`Z_G(X)` agree exactly when {lean}`w'` lies in the double coset $`W_X w W_{\mu}`, where $`W_X` and
$`W_{\mu}` are the stabilizers of {lean}`X` and {lean}`μ` in the Weyl group. -/
theorem orbit_normalizerQuotientToCoadjointOrbit_eq_iff [CompactSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {w w' : T.normalizerQuotient} :
    MulAction.orbit
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))
        (normalizerQuotientToCoadjointOrbit B hB μ w) =
      MulAction.orbit
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))
        (normalizerQuotientToCoadjointOrbit B hB μ w') ↔
      w' ∈ DoubleCoset.doubleCoset w ((T.weylAdjointRepresentation (I := I)).stabilizer X)
        ((T.weylAdjointRepresentation (I := I)).stabilizer μ) := by
  rw [eq_comm, MulAction.orbit_eq_iff, MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · -- If `k • [n_w] = [n_w']` with `k ∈ Z_G(X)`, then `Ad_k (w μ) = w' μ`, and an element `m` of
    -- `Z_G(X)` normalizing `T` does the same: its class `v` lies in `W_X` and
    -- `(v w)⁻¹ w' ∈ W_μ`.
    rintro ⟨⟨k, hk⟩, hkw⟩
    induction w using QuotientGroup.induction_on with | H n =>
    induction w' using QuotientGroup.induction_on with | H n' =>
    rw [normalizerQuotientToCoadjointOrbit_mk, normalizerQuotientToCoadjointOrbit_mk,
      Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul] at hkw
    have hAd := congrArg ((coadjointRepresentation ℝ I G).orbitMap _) hkw
    rw [orbitMap_coadjointRepresentation_bilinForm_mk hB,
      orbitMap_coadjointRepresentation_bilinForm_mk hB, map_mul, mul_apply_eq_comp] at hAd
    obtain ⟨m, hmX, hmN, hm⟩ := hT.exists_mem_stabilizer_mem_normalizer_Ad_eq X.property
      (Ad_mem_lieSubalgebraOfSubgroup n.property μ.property)
      (Ad_mem_lieSubalgebraOfSubgroup n'.property μ.property) hk
      (injective_bilinForm_comp_leftInvariantDerivationLieEquivGroupLieAlgebra hsep hAd)
    set v : T.normalizerQuotient :=
      ((⟨m, hmN⟩ : Subgroup.normalizer (T : Set G)) : T.normalizerQuotient)
    have hv : v ∈ (T.weylAdjointRepresentation (I := I)).stabilizer X :=
      Representation.mem_stabilizer.mpr (Subtype.ext ((T.coe_weylAdjointRepresentation_mk_apply
        ⟨m, hmN⟩ X).trans (mem_stabilizer_continuousAdjointRepresentation_iff.mp hmX)))
    -- `v w` and `w'` agree on `μ`.
    have hvw : T.weylAdjointRepresentation (I := I) (v * (n : T.normalizerQuotient)) μ =
        T.weylAdjointRepresentation (I := I) (n' : T.normalizerQuotient) μ := by
      refine Subtype.ext ?_
      rw [← QuotientGroup.mk_mul, T.coe_weylAdjointRepresentation_mk_apply,
        T.coe_weylAdjointRepresentation_mk_apply, Subgroup.coe_mul, map_mul,
        mul_apply_eq_comp, hm]
    refine ⟨v, hv, (v * n)⁻¹ * n', Representation.mem_stabilizer.mpr ?_, by group⟩
    rw [map_mul, mul_apply_eq_comp, ← hvw, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]
  · -- Conversely `w' = v w u` with `v ∈ W_X` and `u ∈ W_μ`; a representative of `v` lies in
    -- `Z_G(X)` and maps `[n_w]` to `[n_(v w)] = [n_(v w u)]`.
    rintro ⟨v, hv, u, hu, rfl⟩
    obtain ⟨k, hk⟩ := exists_smul_normalizerQuotientToCoadjointOrbit_eq_mul hB μ hv w
    refine ⟨k, hk.trans ((normalizerQuotientToCoadjointOrbit_eq_iff hB hsep μ).mpr ?_)⟩
    rw [map_mul (T.weylAdjointRepresentation (I := I)) (v * w) u, mul_apply_eq_comp,
      Representation.mem_stabilizer.mp hu]

variable (B) in
/-- *The stabilizer orbits of critical points are indexed by $`W_X \backslash W / W_{\mu}`.* Let
{lean}`T` be a maximal torus of a compact Lie group, {lean}`B` an invariant form with trivial left
radical, and {lean}`μ`, {lean}`X` in the Lie algebra $`\mathfrak{t}` of {lean}`T`. Sending the
double coset of $`w` to the orbit of the Weyl group point $`[n_w]` under the adjoint stabilizer
$`Z_G(X)` is a bijection from the double coset space $`W_X \backslash W / W_{\mu}` onto the set of
$`Z_G(X)`-orbits of critical points of the height $`f_X` on the coadjoint orbit of $`B(e(\mu))`. -/
def doubleCosetQuotientEquivOrbitCriticalPoints [CompactSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    DoubleCoset.Quotient
        ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
        ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient) ≃
      MulAction.orbit
          ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
            (X : LeftInvariantDerivation I G)) ''
        criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ))))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ)) y
            (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint X)) := by
  set Z := (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
    (X : LeftInvariantDerivation I G)
  have hrel (w w' : T.normalizerQuotient) :
      DoubleCoset.setoid
          ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
          ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient) w w' ↔
        MulAction.orbit Z (normalizerQuotientToCoadjointOrbit B hB μ w) =
          MulAction.orbit Z (normalizerQuotientToCoadjointOrbit B hB μ w') := by
    rw [DoubleCoset.rel_iff, orbit_normalizerQuotientToCoadjointOrbit_eq_iff hT hB hsep,
      DoubleCoset.mem_doubleCoset]
    simp only [SetLike.mem_coe]
  -- The orbit map `w ↦ Z_G(X) · [n_w]` descends to an injective map on double cosets, whose range
  -- is the set of orbits of critical points.
  let f : DoubleCoset.Quotient
      ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient) → Set _ :=
    Quotient.lift (fun w ↦ MulAction.orbit Z (normalizerQuotientToCoadjointOrbit B hB μ w))
      fun w w' h ↦ (hrel w w').mp h
  have hf : Injective f := fun a b hab ↦ by
    induction a using Quotient.inductionOn with | h w =>
    induction b using Quotient.inductionOn with | h w' =>
    exact Quotient.sound ((hrel w w').mpr hab)
  refine (Equiv.ofInjective f hf).trans (Set.equivOfEq ?_)
  rw [criticalPoints_eq_iUnion_orbit_normalizerQuotientToCoadjointOrbit hT hB hsep μ X.property]
  ext S
  simp only [Set.mem_range, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with | h w =>
    exact ⟨_, ⟨w, MulAction.mem_orbit_self _⟩, rfl⟩
  · rintro ⟨x, ⟨w, hx⟩, rfl⟩
    exact ⟨Quotient.mk _ w, (MulAction.orbit_eq_iff.mpr hx).symm⟩

/-- The double coset of {lean}`w` corresponds to the orbit of the Weyl group point $`[n_w]` under
the adjoint stabilizer $`Z_G(X)`. -/
@[simp]
theorem coe_doubleCosetQuotientEquivOrbitCriticalPoints_mk [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (w : T.normalizerQuotient) :
    (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X
        (DoubleCoset.mk _ _ w) : Set (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)))) =
      MulAction.orbit
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))
        (normalizerQuotientToCoadjointOrbit B hB μ w) :=
  (rfl)

/-- *A height has finitely many critical stabilizer orbits.* Let {lean}`T` be a maximal torus of a
compact Lie group, {lean}`B` an invariant form with trivial left radical, and {lean}`μ`, {lean}`X`
in the Lie algebra $`\mathfrak{t}` of {lean}`T`. The critical points of the height $`f_X` on the
coadjoint orbit of $`B(e(\mu))` form finitely many orbits of the adjoint stabilizer $`Z_G(X)`. -/
theorem finite_image_orbit_criticalPoints [CompactSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    (MulAction.orbit
          ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
            (X : LeftInvariantDerivation I G)) ''
        criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ))))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ)) y
            (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint X))).Finite := by
  have := hT.finite_normalizerQuotient (I := I)
  have : Finite (DoubleCoset.Quotient ((T.weylAdjointRepresentation (I := I)).stabilizer X :
      Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :=
    Quotient.finite _
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X))

/-! ### Full flag manifolds -/

/-- *On a full flag manifold the critical orbits of a height are homeomorphic.* Let {lean}`T` be a
maximal torus of a compact Lie group, {lean}`B` an invariant form with trivial left radical, and
{lean}`μ`, {lean}`X` in the Lie algebra $`\mathfrak{t}` of {lean}`T`, such that the coadjoint
stabilizer of $`B(e(\mu))` is {lean}`T` itself, so that its orbit is the full flag manifold
$`G / T`. Then any two of the orbits $`Z_G(X) \cdot [n_w]` of critical points of the height $`f_X`
are homeomorphic: right translation by $`n_w^{-1} n_w'`, which normalizes {lean}`T`, is a
homeomorphism of $`G / T` commuting with $`Z_G(X)` and carrying $`[n_w]` to $`[n_w']`. -/
theorem nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (hμ : (coadjointRepresentation ℝ I G).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint μ)) = T)
    (d d' : DoubleCoset.Quotient
      ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :
    Nonempty ((doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
        (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)))) ≃ₜ
      (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d' : Set (G ⧸
        (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set K := (coadjointRepresentation ℝ I G).stabilizer
    (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint μ))
  set Z := (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
    (X : LeftInvariantDerivation I G)
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective d.out
  obtain ⟨n', hn'⟩ := QuotientGroup.mk_surjective d'.out
  rw [← DoubleCoset.out_eq' d, ← DoubleCoset.out_eq' d', ← hn, ← hn',
    coe_doubleCosetQuotientEquivOrbitCriticalPoints_mk,
    coe_doubleCosetQuotientEquivOrbitCriticalPoints_mk, normalizerQuotientToCoadjointOrbit_mk,
    normalizerQuotientToCoadjointOrbit_mk]
  -- `m = n⁻¹ n'` normalizes `T = K`, so right translation by `m` is a homeomorphism of `G ⧸ K`.
  have hm : ((n⁻¹ * n' : Subgroup.normalizer (T : Set G)) : G) ∈
      Subgroup.normalizer (K : Set G) := by
    rw [hμ]
    exact (n⁻¹ * n').property
  let b : (Subgroup.normalizer (K : Set G)).op := ⟨MulOpposite.op _, Subgroup.mem_op.mpr hm⟩
  let r : G ⧸ K ≃ₜ G ⧸ K := Homeomorph.smul b
  -- Right translation by `m` commutes with `Z_G(X)` and carries `[n]` to `[n']`.
  have hr (k : Z) : r (k • ((n : G) : G ⧸ K)) = k • ((n' : G) : G ⧸ K) := by
    simp [r, Subgroup.smul_def, b, mul_assoc]
  refine ⟨(r.image _).trans (Homeomorph.setCongr ?_)⟩
  ext y
  simp only [Set.mem_image, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (hr k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, hr k⟩

end TauCeti.Lie
