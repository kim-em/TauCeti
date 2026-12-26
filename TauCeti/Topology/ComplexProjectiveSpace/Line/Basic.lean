/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.Topology.ComplexProjectiveSpace.Sphere2
public import TauCeti.Topology.Grassmannian.ForgetLast
public import TauCeti.Topology.MappingSpace.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective lines of $`\mathrm{CP}^n` as two-spheres

An ordered orthonormal two-frame $`f = (f_0, f_1)` of $`\mathbb{C}^{n+1}` spans a complex plane,
whose projective line in $`\mathrm{CP}^n` is the image of $`[a : b] \mapsto [a f_0 + b f_1]`
({forward}`TauCeti.ComplexProjectiveSpace.lineMap`). Read through the homeomorphism
$`\mathrm{CP}^1 \simeq_t S^2` induced by the Hopf map $`h : S^3 \to S^2`
({name}`TauCeti.ComplexProjectiveSpace.homeomorphSphere2`), this parametrizes the line by the
two-sphere: the map $`\sigma_f : S^2 \to \mathrm{CP}^n`, $`h (a, b) \mapsto [a f_0 + b f_1]`
({forward}`TauCeti.ComplexProjectiveSpace.lineSphereFamily`), is injective, sends the north pole to
$`[f_0]` and the south pole to $`[f_1]`, depends continuously on the frame, and is unchanged when
both vectors of the frame are multiplied by the same unit complex number. It is equivariant under
the unitary group. On $`\mathrm{CP}^1` itself, $`\sigma_f` is a bijection $`S^2 \to \mathrm{CP}^1`
for every frame.

In the proof of Proposition 6.38 of Barraud–Damian–Humilière–Oancea, a point $`p` of
$`\mathrm{CP}^n` and a unit tangent vector at $`p` determine a unique complex projective line
through $`p` tangent to it, a round two-sphere, and these spheres form the family
$`\sigma : T^1\mathrm{CP}^n \to \operatorname{Map}(S^2, \mathrm{CP}^n)` over $`\mathrm{CP}^n`. In
the frame description, $`p = [f_0]`, the unit tangent vectors at $`p` are the unit vectors $`f_1` of
the complex orthogonal complement of $`f_0`, and the line through $`p` tangent to $`f_1` is the
projective line of $`(f_0, f_1)`. The family $`\sigma_f` of all frames lies over $`\mathrm{CP}^n`
through evaluation at the north pole
({forward}`TauCeti.ComplexProjectiveSpace.mappingSpaceEval_comp_lineSphereFamily`), and since it is
invariant under the diagonal circle it factors through the unit tangent bundle. Over the point
$`p = [u]`, the based family $`\sigma_p : S(u^\perp) \to \operatorname{Map}_*(S^2, \mathrm{CP}^n)`,
$`w \mapsto \sigma_{(u, w)}` ({forward}`TauCeti.ComplexProjectiveSpace.lineSphereFamilyFiber`), is
the family of two-spheres through $`p` whose class $`\sigma_{p*}[S(u^\perp)]` the source shows to be
nonzero in $`H_{2n-1}(\Omega^2 \mathrm{CP}^n)`; that computation is not part of this file.

## Main declarations

* {forward}`TauCeti.ComplexProjectiveSpace.lineVector`: the embedding
  $`(a, b) \mapsto a f_0 + b f_1` of unit spheres $`S^3 \to S^{2n+1}`, with
  {forward (full := TauCeti.ComplexProjectiveSpace.coe_lineVector_apply)}`coe_lineVector_apply`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineVector_smul)}`lineVector_smul`,
  {forward (full := TauCeti.ComplexProjectiveSpace.isometry_lineVector)}`isometry_lineVector` and
  {forward (full := TauCeti.ComplexProjectiveSpace.lineVector_injective)}`lineVector_injective`.
* {forward}`TauCeti.ComplexProjectiveSpace.lineMap`: $`(f, [a : b]) \mapsto [a f_0 + b f_1]`,
  jointly continuous, with
  {forward (full := TauCeti.ComplexProjectiveSpace.lineMap_mk_lineVector)}`lineMap_mk_lineVector`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineMap_mk)}`lineMap_mk` and
  {forward (full := TauCeti.ComplexProjectiveSpace.lineMap_mk_single_zero)}`lineMap_mk_single_zero`.
* {forward}`TauCeti.ComplexProjectiveSpace.lineSphereFamily`: the projective line of a frame as a
  map $`S^2 \to \mathrm{CP}^n`, with
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_apply_hopfSphere2)}`lineSphereFamily_apply_hopfSphere2`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_apply_north)}`lineSphereFamily_apply_north`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_apply_south)}`lineSphereFamily_apply_south`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_injective)}`lineSphereFamily_injective`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_eq_of_smul)}`lineSphereFamily_eq_of_smul`,
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_unitaryMap)}`lineSphereFamily_unitaryMap`
  and
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamily_bijective)}`lineSphereFamily_bijective`.
* {forward}`TauCeti.ComplexProjectiveSpace.lineSphereFamilyFiber`: the based family over a point,
  with
  {forward (full := TauCeti.ComplexProjectiveSpace.lineSphereFamilyFiber_apply_south)}`lineSphereFamilyFiber_apply_south`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.5, proof of Proposition 6.38.
-/

public section

noncomputable section

open Metric Real ComplexConjugate Matrix

namespace TauCeti

namespace ComplexProjectiveSpace

/-! ### The projective line of an orthonormal two-frame -/

section Line

variable {n : ℕ}

/-- *The embedding of unit spheres of an orthonormal two-frame*: the isometric embedding
$`S^3 \to S^{2n+1}`, $`(a, b) \mapsto a f_0 + b f_1`, which covers the projective line of {lean}`f`.
-/
def lineVector (f : finiteOrthonormalFrame ℂ 2 (n + 1)) :
    C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  ⟨f.property.synthesisMapIsometry.unitSphereMap, LinearIsometry.continuous_unitSphereMap _⟩

/-- The embedding of unit spheres of {lean}`f` sends $`(a, b)` to $`a f_0 + b f_1`. -/
@[simp]
theorem coe_lineVector_apply (f : finiteOrthonormalFrame ℂ 2 (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (lineVector f v : EuclideanSpace ℂ (Fin (n + 1))) =
      (v : EuclideanSpace ℂ (Fin 2)) 0 • WithLp.toLp 2 (f.val 0) +
        (v : EuclideanSpace ℂ (Fin 2)) 1 • WithLp.toLp 2 (f.val 1) := by
  simp [lineVector, Fin.sum_univ_two]

/-- The embedding of unit spheres of {lean}`f` commutes with unit complex scalars. -/
theorem lineVector_smul (f : finiteOrthonormalFrame ℂ 2 (n + 1)) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : lineVector f (c • v) = c • lineVector f v :=
  Subtype.ext <| by simp [lineVector]

/-- The embedding of unit spheres of {lean}`f` is an isometry. -/
theorem isometry_lineVector (f : finiteOrthonormalFrame ℂ 2 (n + 1)) : Isometry (lineVector f) :=
  LinearIsometry.isometry_unitSphereMap _

/-- The embedding of unit spheres of {lean}`f` is injective. -/
theorem lineVector_injective (f : finiteOrthonormalFrame ℂ 2 (n + 1)) :
    Function.Injective (lineVector f) :=
  (isometry_lineVector f).injective

private theorem continuous_lineVector :
    Continuous fun q : finiteOrthonormalFrame ℂ 2 (n + 1) ×
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      lineVector q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_lineVector_apply]
  have hv (i : Fin 2) : Continuous fun q : finiteOrthonormalFrame ℂ 2 (n + 1) ×
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ (q.2 : EuclideanSpace ℂ (Fin 2)) i :=
    (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp continuous_snd)
  have hf (i : Fin 2) : Continuous fun q : finiteOrthonormalFrame ℂ 2 (n + 1) ×
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (WithLp.toLp 2 (q.1.val i) : EuclideanSpace ℂ (Fin (n + 1))) :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp continuous_fst))
  exact ((hv 0).smul (hf 0)).add ((hv 1).smul (hf 1))

variable (n) in
/-- *The projective line of an orthonormal two-frame*: $`(f, [a : b]) \mapsto [a f_0 + b f_1]`, as a
jointly continuous map $`V_2(\mathbb{C}^{n+1}) \times \mathrm{CP}^1 \to \mathrm{CP}^n`. -/
def lineMap :
    C(finiteOrthonormalFrame ℂ 2 (n + 1) × ComplexProjectiveSpace 1, ComplexProjectiveSpace n) where
  toFun q := ComplexProjectiveSpace.lift 1 (fun v ↦ mk n (lineVector q.1 v))
    (fun c v ↦ by rw [lineVector_smul, mk_smul]) q.2
  continuous_toFun := by
    -- `id × mk` is a quotient map, through which the map is `(f, v) ↦ [a f₀ + b f₁]`.
    rw [(IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk 1)).isQuotientMap.continuous_iff]
    exact ((continuous_mk n).comp continuous_lineVector).congr fun q ↦
      (ComplexProjectiveSpace.lift_mk 1 (fun v ↦ mk n (lineVector q.1 v)) _ q.2).symm

/-- *The projective line of {lean}`f` is covered by its embedding of unit spheres*: it sends $`[v]`
to {lean}`[lineVector f v]`. -/
theorem lineMap_mk_lineVector (f : finiteOrthonormalFrame ℂ 2 (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lineMap n (f, mk 1 v) = mk n (lineVector f v) :=
  ComplexProjectiveSpace.lift_mk 1 _ _ v

/-- The projective line of {lean}`f` sends $`[a : b]` to $`[a f_0 + b f_1]`. -/
theorem lineMap_mk (f : finiteOrthonormalFrame ℂ 2 (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℂ (Fin (n + 1))) =
      (v : EuclideanSpace ℂ (Fin 2)) 0 • WithLp.toLp 2 (f.val 0) +
        (v : EuclideanSpace ℂ (Fin 2)) 1 • WithLp.toLp 2 (f.val 1)) :
    lineMap n (f, mk 1 v) = mk n x := by
  obtain rfl : x = lineVector f v := Subtype.ext (hx.trans (coe_lineVector_apply f v).symm)
  exact lineMap_mk_lineVector f v

/-- *The projective line of {lean}`f` passes through $`[f_0]`*: it sends $`[1 : 0]` to $`[f_0]`. -/
@[simp]
theorem lineMap_mk_single_zero (f : finiteOrthonormalFrame ℂ 2 (n + 1)) :
    lineMap n (f, mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩) = mk n (f.toSphere 0) :=
  lineMap_mk f _ _ (by simp)

variable (n) in
/-- *The projective line of an orthonormal two-frame as a two-sphere*: the map
$`\sigma_f : S^2 \to \mathrm{CP}^n`, $`h (a, b) \mapsto [a f_0 + b f_1]`, read through
$`\mathrm{CP}^1 \simeq_t S^2`, depending continuously on the frame $`f`. -/
def lineSphereFamily :
    C(finiteOrthonormalFrame ℂ 2 (n + 1), C(Sphere2, ComplexProjectiveSpace n)) :=
  ((lineMap n).comp ((ContinuousMap.id _).prodMap
    homeomorphSphere2.symm.toContinuousMap)).curry

/-- The two-sphere of a frame is its projective line, read through $`\mathrm{CP}^1 \simeq_t S^2`. -/
theorem lineSphereFamily_apply (f : finiteOrthonormalFrame ℂ 2 (n + 1)) (x : Sphere2) :
    lineSphereFamily n f x = lineMap n (f, homeomorphSphere2.symm x) :=
  (rfl)

/-- *The two-sphere of a frame {lean}`f` sends $`h(a, b)` to $`[a f_0 + b f_1]`*, where $`h` is the
Hopf map. Since the Hopf map is onto, this determines the two-sphere. -/
theorem lineSphereFamily_apply_hopfSphere2 (f : finiteOrthonormalFrame ℂ 2 (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℂ (Fin (n + 1))) =
      (v : EuclideanSpace ℂ (Fin 2)) 0 • WithLp.toLp 2 (f.val 0) +
        (v : EuclideanSpace ℂ (Fin 2)) 1 • WithLp.toLp 2 (f.val 1)) :
    lineSphereFamily n f (hopfSphere2 v) = mk n x := by
  rw [lineSphereFamily_apply, homeomorphSphere2_symm_hopfSphere2, lineMap_mk f v x hx]

/-- *The north pole of the two-sphere of {lean}`f` is $`[f_0]`.* -/
@[simp]
theorem lineSphereFamily_apply_north (f : finiteOrthonormalFrame ℂ 2 (n + 1)) :
    lineSphereFamily n f Sphere2.north = mk n (f.toSphere 0) := by
  rw [← hopfSphere2_single_zero, lineSphereFamily_apply_hopfSphere2 f _ (f.toSphere 0) (by simp)]

/-- *The south pole of the two-sphere of {lean}`f` is $`[f_1]`.* -/
@[simp]
theorem lineSphereFamily_apply_south (f : finiteOrthonormalFrame ℂ 2 (n + 1)) :
    lineSphereFamily n f Sphere2.south = mk n (f.toSphere 1) := by
  rw [← hopfSphere2_single_one, lineSphereFamily_apply_hopfSphere2 f _ (f.toSphere 1) (by simp)]

/-- *The family lies over $`\mathrm{CP}^n`*: evaluation at the north pole sends the two-sphere of
$`f` to $`[f_0]`. -/
theorem mappingSpaceEval_comp_lineSphereFamily :
    mappingSpaceEval Sphere2.north ∘ lineSphereFamily n =
      fun f : finiteOrthonormalFrame ℂ 2 (n + 1) ↦ mk n (f.toSphere 0) :=
  funext fun f ↦ (mappingSpaceEval_apply _ _).trans (lineSphereFamily_apply_north f)

/-- *The two-sphere of a frame is injective*: it parametrizes the projective line of the frame
once. -/
theorem lineSphereFamily_injective (f : finiteOrthonormalFrame ℂ 2 (n + 1)) :
    Function.Injective (lineSphereFamily n f) := by
  intro x y hxy
  obtain ⟨v, rfl⟩ := hopfSphere2_surjective x
  obtain ⟨w, rfl⟩ := hopfSphere2_surjective y
  rw [lineSphereFamily_apply_hopfSphere2 f v _ (coe_lineVector_apply f v),
    lineSphereFamily_apply_hopfSphere2 f w _ (coe_lineVector_apply f w), mk_eq_mk_iff] at hxy
  obtain ⟨c, hc⟩ := hxy
  rw [← lineVector_smul] at hc
  rw [← lineVector_injective f hc, hopfSphere2_smul]

/-- *The two-sphere depends only on the frame up to a unit scalar*: multiplying both vectors of
{lean}`f` by the same unit complex number {lean}`c` does not change it. So the family factors
through the quotient of the frames by the diagonal circle, the unit tangent bundle of
$`\mathrm{CP}^n`. -/
theorem lineSphereFamily_eq_of_smul (c : sphere (0 : ℂ) 1)
    {f f' : finiteOrthonormalFrame ℂ 2 (n + 1)} (h : ∀ i, f'.val i = (c : ℂ) • f.val i) :
    lineSphereFamily n f' = lineSphereFamily n f := by
  ext1 x
  obtain ⟨v, rfl⟩ := hopfSphere2_surjective x
  rw [lineSphereFamily_apply_hopfSphere2 f' v (c • lineVector f v)
      (by simp [coe_lineVector_apply, h, WithLp.toLp_smul, smul_add, smul_comm (c : ℂ)]),
    mk_smul, lineSphereFamily_apply_hopfSphere2 f v _ (coe_lineVector_apply f v)]

/-- *The family is equivariant under the unitary group*: applying a unitary matrix {lean}`A` to the
frame moves its two-sphere by {lean}`A`. -/
theorem lineSphereFamily_unitaryMap (A : unitaryGroup (Fin (n + 1)) ℂ)
    (f : finiteOrthonormalFrame ℂ 2 (n + 1)) (x : Sphere2) :
    lineSphereFamily n (finiteOrthonormalFrame.unitaryMap A f) x = A • lineSphereFamily n f x := by
  obtain ⟨v, rfl⟩ := hopfSphere2_surjective x
  rw [lineSphereFamily_apply_hopfSphere2 f v _ (coe_lineVector_apply f v), smul_mk]
  refine lineSphereFamily_apply_hopfSphere2 _ v _ ?_
  simp [coe_lineVector_apply, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- *On $`\mathrm{CP}^1`, the two-sphere of every frame is a bijection $`S^2 \to \mathrm{CP}^1`*: an
orthonormal two-frame of $`\mathbb{C}^2` is a basis, so every complex line of $`\mathbb{C}^2` is
spanned by some $`a f_0 + b f_1`. -/
theorem lineSphereFamily_bijective (f : finiteOrthonormalFrame ℂ 2 2) :
    Function.Bijective (lineSphereFamily 1 f) := by
  refine ⟨lineSphereFamily_injective f, fun p ↦ ?_⟩
  induction p using ComplexProjectiveSpace.inductionOn with | h y => ?_
  -- The coordinate isometry of the frame is an injective endomorphism of `ℂ²`, hence onto.
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective
    (f := f.property.synthesisMapIsometry.toLinearMap) f.property.synthesisMapIsometry.injective
    (y : EuclideanSpace ℂ (Fin 2))
  have hx1 : x ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← f.property.synthesisMapIsometry.norm_map]
    exact (congrArg norm hx).trans (norm_eq_of_mem_sphere y)
  refine ⟨hopfSphere2 ⟨x, hx1⟩, ?_⟩
  rw [lineSphereFamily_apply_hopfSphere2 f _ _ (coe_lineVector_apply f _)]
  refine congrArg (mk 1) (Subtype.ext ?_)
  rw [coe_lineVector_apply]
  simpa [Orthonormal.synthesisMapIsometry_apply, Fin.sum_univ_two] using hx

/-- *The family of two-spheres through a point.* For a unit vector $`u = f_0` of
$`\mathbb{C}^{n+1}`, the unit vectors $`w` of the complex orthogonal complement of $`u` parametrize
the unit tangent vectors of $`\mathrm{CP}^n` at $`[u]`; the two-sphere of the frame $`(u, w)` is the
projective line through $`[u]` tangent to $`w`, a based map
$`(S^2, \mathrm{north}) \to (\mathrm{CP}^n, [u])`. -/
def lineSphereFamilyFiber (f : finiteOrthonormalFrame ℂ 1 (n + 1)) :
    C(sphere (0 : f.complement) 1,
      BasedMap Sphere2 (ComplexProjectiveSpace n) Sphere2.north (mk n (f.toSphere 0))) where
  toFun w := ⟨lineSphereFamily n (f.snoc w),
    (lineSphereFamily_apply_north _).trans
      (congrArg (mk n) (f.toSphere_snoc_castSucc w 0))⟩
  continuous_toFun :=
    ((lineSphereFamily n).continuous.comp (finiteOrthonormalFrame.continuous_snoc f)).subtype_mk _

/-- On the fibre over $`[u]`, the family of two-spheres is the two-sphere of the frame $`(u, w)`. -/
@[simp]
theorem coe_lineSphereFamilyFiber_apply (f : finiteOrthonormalFrame ℂ 1 (n + 1))
    (w : sphere (0 : f.complement) 1) :
    (lineSphereFamilyFiber f w : C(Sphere2, ComplexProjectiveSpace n)) =
      lineSphereFamily n (f.snoc w) :=
  (rfl)

/-- The two-sphere through $`[u]` tangent to {lean}`w` sends the south pole to $`[w]`. -/
theorem lineSphereFamilyFiber_apply_south (f : finiteOrthonormalFrame ℂ 1 (n + 1))
    (w : sphere (0 : f.complement) 1) :
    (lineSphereFamilyFiber f w : C(Sphere2, ComplexProjectiveSpace n)) Sphere2.south =
      mk n ⟨w.val.val, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 w.property)⟩ := by
  rw [coe_lineSphereFamilyFiber_apply, lineSphereFamily_apply_south]
  exact congrArg (mk n) (f.toSphere_snoc_last w)

/-- The two-sphere through $`[u]` tangent to {lean}`w` sends $`h(a, b)` to $`[a u + b w]`. -/
theorem lineSphereFamilyFiber_apply_hopfSphere2 (f : finiteOrthonormalFrame ℂ 1 (n + 1))
    (w : sphere (0 : f.complement) 1) (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℂ (Fin (n + 1))) =
      (v : EuclideanSpace ℂ (Fin 2)) 0 • WithLp.toLp 2 (f.val 0) +
        (v : EuclideanSpace ℂ (Fin 2)) 1 • (w : EuclideanSpace ℂ (Fin (n + 1)))) :
    (lineSphereFamilyFiber f w : C(Sphere2, ComplexProjectiveSpace n)) (hopfSphere2 v) =
      mk n x := by
  rw [coe_lineSphereFamilyFiber_apply]
  refine lineSphereFamily_apply_hopfSphere2 _ v x ?_
  rw [hx]
  congr 2
  · simpa using (congrArg (WithLp.toLp 2) (f.snoc_castSucc w 0)).symm
  · simpa using (congrArg (WithLp.toLp 2) (f.snoc_last w)).symm

end Line

end ComplexProjectiveSpace

end TauCeti
