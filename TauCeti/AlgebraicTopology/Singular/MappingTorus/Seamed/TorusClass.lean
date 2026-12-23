/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.SweptTorus
public import TauCeti.Topology.MappingTorus.Symm
import TauCeti.Topology.Homotopy.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Torus classes of loops of seamed paths

Let $`\varphi : F \simeq_{t} F` be a homeomorphism with mapping torus $`Y_{\varphi}`. A
$`\varphi`-seamed path $`\gamma`, a path with $`\gamma 1 = \varphi (\gamma 0)`, is a section of the
projection $`Y_{\varphi} \to S^1` ({name}`TauCeti.SeamedPath.sectionHomeomorph`), and so a free loop
of $`Y_{\varphi}` ({name}`TauCeti.SeamedPath.sectionLoop`). A loop $`s \mapsto \gamma_s` of seamed
paths therefore sweeps out the torus $`(t, s) \mapsto \operatorname{mk}(\varphi, \gamma_s(t), t)` in
the mapping torus. This is a torus in $`Y_{\varphi}`, not in general the image of a torus or of a
sphere in $`F`.

The *torus class* of a loop of seamed paths ({forward}`TauCeti.SeamedPath.torusClassHom`) is the
class of this torus in $`H_2(Y_{\varphi}; \mathbb{Z})`: the torus class
{name}`TauCeti.freeLoopTorusClassHom` of the loop of free loops
$`s \mapsto \operatorname{sectionLoop}(\varphi, \gamma_s)`. It is a homomorphism on the fundamental
group of the space of seamed paths. In the Floer theory of a symplectomorphism $`\varphi`, whose
configuration space is the space of $`\varphi`-seamed paths, the symplectic area and the first Chern
number are evaluated on these classes; they play the role that the classes of spheres play for the
contractible free loops of Hamiltonian Floer theory.

The torus class is defined through cubical chains. It is the push-forward of the class
$`[S^1] \times [S^1]` of the parameter torus ({lean}`TauCeti.addCircleProdFundamentalClass 1 1`)
along the swept torus $`(t, s) \mapsto \operatorname{mk}(\varphi, \gamma_s(t), t)` of any circle
$`s \mapsto \gamma_s` of seamed paths tracing the loop, with no sign
({forward}`TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_singularHomologyMap`), by the corresponding
statement for loops of free loops
({name}`TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap`). Every loop is traced by
such a circle, so the group of torus classes at $`\gamma` consists of the classes of the tori swept
out by circles of seamed paths through $`\gamma`
({forward}`TauCeti.SeamedPath.exists_torusClassHom_eq_singularHomologyMap`). With the Wang boundary
of swept tori
({name}`TauCeti.SeamedPath.torusWangSign_smul_wangδ_singularHomologyMap_sectionFamily_comp_prodSwap`),
the mapping-torus boundary of the torus class of a loop is the class of its loop of start points:
$`\varepsilon \cdot \partial [(t, s) \mapsto \operatorname{mk}(\varphi, \gamma_s(t), t)] = [s \mapsto \gamma_s(0)]`
({forward}`TauCeti.SeamedPath.torusWangSign_smul_wangδ_torusClassHom_ofMul_mk`).

Reversing time, $`\gamma \mapsto \gamma(1 - \cdot)`, turns $`\varphi`-seamed paths into
$`\varphi^{-1}`-seamed paths ({name}`TauCeti.SeamedPath.symmHomeomorph`), and the mapping tori of
$`\varphi` and $`\varphi^{-1}` are homeomorphic by $`[x, t] \mapsto [x, 1 - t]`
({name}`TauCeti.MappingTorus.symmHomeomorph`). A reversed loop of seamed paths sweeps out the image
of the torus swept out by the loop, with the circle coordinate of the sections reversed, so its
torus class is minus the image of the torus class of the loop
({forward}`TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`). This is the sign by
which the periods of the Floer theory of $`\varphi^{-1}` are read from those of $`\varphi`.

Reflecting the loop coordinate, $`s \mapsto \gamma_{-s}`, is a different operation. In the Floer
theory of a symplectomorphism it relates two sign conventions for cylinders $`u(s, t)`: the
reflection $`v(s, t) = u(-s, t)` exchanges the Floer equations of an almost complex structure and of
its negative, and the two conventions read swept tori on differently ordered parameter tori. The
reflected loop, read with its loop coordinate first as
$`(s, t) \mapsto mk \varphi (\gamma_{-s} t) t`, sweeps exactly the torus class of the loop, read
with the circle coordinate first
({forward}`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_eq_torusClassHom`): the two
parametrizations differ by the quarter turn $`(s, t) \mapsto (t, -s)` of the parameter torus, of
Jacobian determinant $`+1`, which preserves its class
({name}`TauCeti.singularHomologyMap_prodSwap_comp_prodMap_neg_addCircleProdFundamentalClass`). Read
with the circle coordinate first, as $`(t, s) \mapsto mk \varphi (\gamma_{-s} t) t`, the reflected
loop sweeps minus the torus class, since $`(t, s) \mapsto (t, -s)` reverses the orientation:
{forward}`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_comp_prodSwap_eq_neg_torusClassHom`.

## Main definitions

* {forward_lean}`TauCeti.SeamedPath.torusClassHom φ γ`: the torus class
  $`\pi_1(\operatorname{SeamedPath}(\varphi), \gamma) \to H_2(Y_{\varphi}; \mathbb{Z})` of loops of
  $`\varphi`-seamed paths.

## Main results

* {forward}`TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_singularHomologyMap`: the torus class of a
  loop of seamed paths is the push-forward of the class of the parameter torus along the torus it
  sweeps out.
* {forward}`TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_nsmul`: a seamed map periodic in $`s`
  traces over $`n` periods $`n` times the torus class it traces over one period.
* {forward}`TauCeti.SeamedPath.exists_torusClassHom_eq_singularHomologyMap`: every torus class is
  the class of a torus swept out by a circle of seamed paths.
* {forward}`TauCeti.SeamedPath.torusClassHom_ofMul_mk_eq_zsmul_of_apply_add`: traversing a periodic
  seamed map $`n` times multiplies its torus class by $`n`.
* {forward}`TauCeti.SeamedPath.torusWangSign_smul_wangδ_torusClassHom_ofMul_mk`: the mapping-torus
  boundary of the torus class of a loop of seamed paths is the class of its loop of start points.
* {forward}`TauCeti.SeamedPath.torusClassHom_ofMul_map_of_sectionLoop`: a map of seamed paths
  carrying sections to their images under a map of mapping tori carries torus classes to their
  images.
* {forward}`TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`: reversing time in a
  loop of seamed paths negates its torus class, read through the homeomorphism
  $`Y_{\varphi} \to Y_{\varphi^{-1}}`.
* {forward}`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_eq_torusClassHom`:
  the reflected loop, read loop coordinate first, sweeps the torus class of the loop.
* The reflected loop, read circle coordinate first, sweeps minus the torus class of the loop:
  {forward}`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_neg_comp_prodSwap_eq_neg_torusClassHom`

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* S. Dostoglou and D. A. Salamon, _Self-dual instantons and holomorphic curves_, Ann. of Math. 139
  (1994), 581–640.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Topology.Homotopy

namespace TauCeti.SeamedPath

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- *The torus class of a loop of seamed paths*: the homomorphism
$`\pi_1(\operatorname{SeamedPath}(\varphi), \gamma) \to H_2(Y_{\varphi}; \mathbb{Z})` sending a loop
$`s \mapsto \gamma_s` of {lean}`φ`-seamed paths at {lean}`γ` to the class of the torus
$`(t, s) \mapsto \operatorname{mk}(\varphi, \gamma_s(t), t)` that it sweeps out in the mapping
torus. It is the torus class {name}`TauCeti.freeLoopTorusClassHom` of the loop of free loops
$`s \mapsto \operatorname{sectionLoop}(\varphi, \gamma_s)`. -/
def torusClassHom (γ : SeamedPath φ) :
    Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (MappingTorus φ)) :=
  (freeLoopTorusClassHom (MappingTorus φ) (sectionLoop φ γ)).comp
    (HomotopyGroup.mapHom (sectionLoop φ) rfl).toAdditive

/-- The torus class of a loop of seamed paths is the torus class of its loop of free loops of the
mapping torus. -/
theorem torusClassHom_apply (γ : SeamedPath φ)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom φ γ a =
      freeLoopTorusClassHom (MappingTorus φ) (sectionLoop φ γ)
        (Additive.ofMul (HomotopyGroup.map (sectionLoop φ) rfl a.toMul)) :=
  (rfl)

/-- The free loop of the section of a seamed path sweeps the section: the torus swept out by the
circle of free loops {lean}`fun s ↦ sectionLoop φ (ℓ s)` is the family of sections of {lean}`ℓ`,
read with the circle coordinate $`t` of the sections first. -/
theorem freeLoopTorusMap_sectionLoop_comp (ℓ : C(UnitAddCircle, SeamedPath φ)) :
    freeLoopTorusMap ((sectionLoop φ).comp ℓ) =
      (sectionFamily φ ℓ).comp ContinuousMap.prodSwap := by
  ext ⟨t, s⟩
  simp [sectionLoop_apply]

/-- *The torus class of a loop of seamed paths is the class of the torus it sweeps out.* Let
{lean}`p` be a loop of {lean}`φ`-seamed paths at {lean}`γ`, and let
$`\mathcal{l} : S^1 \to \operatorname{SeamedPath}(\varphi)` be the same loop parametrized by the
circle, $`\mathcal{l} [t] = p t`. Then the torus class of {lean}`p` is the push-forward of the class
$`[S^1] \times [S^1]` of the parameter torus $`(t, s)` along the swept torus
$`(t, s) \mapsto \operatorname{mk}(\varphi, \mathcal{l}(s)(t), t)`. -/
theorem torusClassHom_ofMul_mk_eq_singularHomologyMap {γ : SeamedPath φ}
    (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) :
    torusClassHom φ γ (Additive.ofMul ⟦p⟧) =
      ContinuousMap.singularHomologyMap ℤ 2 ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1) := by
  rw [torusClassHom_apply, ← freeLoopTorusMap_sectionLoop_comp]
  -- The image of the class of `p` in the free loops of the mapping torus is the class of the image
  -- of `p` (`HomotopyGroup.map_mk`, by definition).
  exact freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap (GenLoop.map (sectionLoop φ) rfl p)
    ((sectionLoop φ).comp ℓ) fun t ↦ by rw [ContinuousMap.comp_apply, hℓ, GenLoop.map_apply]

/-- *The torus class over {lean}`n` periods.* Let $`u : \mathbb{R} \times \mathbb{R} \to F` be
continuous with the seam relation $`u (s, t + 1) = \varphi (u (s, t))` and periodic of period
{lean}`T` in $`s`, and let {lean}`p` and {lean}`q` be the loops of {lean}`φ`-seamed paths at
{lean}`γ` that it traces over one period and over {lean}`n` periods, $`p(s) = u(T s, \cdot)` and
$`q(s) = u(n T s, \cdot)`. Then the torus class of {lean}`q` is {lean}`n` times that of {lean}`p`:
{lean}`q` is the {lean}`n`-th power of {lean}`p` in the fundamental group of the space of seamed
paths. -/
theorem torusClassHom_ofMul_mk_eq_nsmul {γ : SeamedPath φ} {u : ℝ × ℝ → F} (hu : Continuous u)
    (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ} (hper : ∀ s t, u (s + T, t) = u (s, t))
    (n : ℕ) {p q : Ω^ (Fin 1) (SeamedPath φ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hq : ∀ s t : unitInterval, (q fun _ ↦ s).val t = u (n * T * s, t)) :
    torusClassHom φ γ (Additive.ofMul ⟦q⟧) = n • torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  -- The paths `u (s, ·)` form a continuous `T`-periodic curve `c` of seamed paths through `γ`.
  let c : C(ℝ, SeamedPath φ) := continuousFamily (fun z : ℝ × unitInterval ↦ u (z.1, z.2))
    (by fun_prop) fun s ↦ by simpa using hseam s 0
  have hc : Function.Periodic c T := fun s ↦ SeamedPath.ext fun t ↦ by simp [c, hper]
  have hγ : γ = c 0 := SeamedPath.ext fun t ↦ by
    rw [← GenLoop.boundary p (fun _ ↦ 0) ⟨0, Or.inl rfl⟩, hp]
    simp [c]
  subst hγ
  -- A loop traced by `u` over a period `S` is the loop of `c` over that period.
  have hloop {r : Ω^ (Fin 1) (SeamedPath φ) (c 0)} {S : ℝ} (hS : Function.Periodic c S)
      (hr : ∀ s t : unitInterval, (r fun _ ↦ s).val t = u (S * s, t)) :
      ⟦r⟧ = HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hS.loop c.continuous 0))) := by
    rw [HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk]
    congr 1
    ext s t
    have hs : s = fun _ ↦ s 0 := funext fun i ↦ congrArg s (Subsingleton.elim i 0)
    conv_lhs => rw [hs]
    simp [GenLoop.genLoopEquivOfUnique_symm_apply, hr, c, mul_comm]
  set a : HomotopyGroup (Fin 1) (SeamedPath φ) (c 0) := ⟦p⟧ with ha
  have hpq : (⟦q⟧ : HomotopyGroup (Fin 1) (SeamedPath φ) (c 0)) = a ^ n := by
    rw [ha, hloop hc hp, hloop (S := n * T) (by simpa [nsmul_eq_mul] using hc.nsmul n) hq,
      ← map_pow, ← Function.Periodic.fromPath_mk_loop_nsmul]
    congr 3
    ext s
    simp [nsmul_eq_mul]
  rw [hpq, ofMul_pow, map_nsmul]

/-- *Every torus class of seamed paths is swept out by a circle of seamed paths.* Every element of
$`\pi_1(\operatorname{SeamedPath}(\varphi), \gamma)` has the torus class of the torus
$`(t, s) \mapsto \operatorname{mk}(\varphi, \mathcal{l}(s)(t), t)` swept out by some circle
$`\mathcal{l}` of seamed paths through $`\mathcal{l} [0] = \gamma`. -/
theorem exists_torusClassHom_eq_singularHomologyMap {γ : SeamedPath φ}
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    ∃ ℓ : C(UnitAddCircle, SeamedPath φ), ℓ ((0 : ℝ) : UnitAddCircle) = γ ∧
      torusClassHom φ γ a =
        ContinuousMap.singularHomologyMap ℤ 2 ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap)
          (addCircleProdFundamentalClass 1 1) := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn with | h p =>
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  exact ⟨ℓ, (hℓ 0).trans (GenLoop.boundary p _ ⟨0, Or.inl rfl⟩),
    torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ⟩

/-- *Traversing a periodic seamed map {lean}`n` times multiplies its torus class by {lean}`n`.* Let
$`u : \mathbb{R} \times \mathbb{R} \to F` be continuous with the seam relation
$`u (s, t + 1) = \varphi (u (s, t))` and periodic in $`s` with period {lean}`T`. Let {lean}`p` be
the loop of seamed paths $`u(T s, \cdot)` and {lean}`q` the loop $`u(n T s, \cdot)`, both at
{lean}`γ`, for an integer {lean}`n`. Then the torus class of {lean}`q` is {lean}`n` times that of
{lean}`p`: the circle of seamed paths tracing {lean}`q` is the circle tracing {lean}`p` composed
with the {lean}`n`-fold cover $`\theta \mapsto n \cdot \theta` of $`\mathbb{R} / \mathbb{Z}`, which
multiplies the class of the parameter torus by {lean}`n`. -/
theorem torusClassHom_ofMul_mk_eq_zsmul_of_apply_add {γ : SeamedPath φ} {u : ℝ × ℝ → F}
    (hu : Continuous u) (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t))) {T : ℝ}
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (n : ℤ) {p q : Ω^ (Fin 1) (SeamedPath φ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hq : ∀ s t : unitInterval, (q fun _ ↦ s).val t = u (n * T * s, t)) :
    torusClassHom φ γ (Additive.ofMul ⟦q⟧) = n • torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  obtain ⟨ℓ, hℓ⟩ := exists_unitAddCircle_apply_eq_of_apply_add hu hseam hper
  let μ : C(UnitAddCircle, UnitAddCircle) := ⟨fun θ ↦ n • θ, continuous_zsmul n⟩
  have hp' : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t) := fun t ↦
    ext fun s ↦ (hℓ t s).trans (hp t s).symm
  have hμ (x : ℝ) : μ x = ((n * x : ℝ) : UnitAddCircle) := by
    rw [ContinuousMap.coe_mk, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  -- The circle `ℓ ∘ μ` traces `q`, since `n • [t] = [n t]` in `ℝ / ℤ`.
  have hq' : ∀ t : unitInterval, (ℓ.comp μ) (t : ℝ) = q (fun _ ↦ t) := fun t ↦ ext fun s ↦ by
    rw [ContinuousMap.comp_apply, hq, hμ, hℓ, mul_left_comm, mul_assoc]
  -- Its swept torus is the swept torus of `ℓ` after winding the loop coordinate `n` times.
  have hswept : (sectionFamily φ (ℓ.comp μ)).comp ContinuousMap.prodSwap =
      ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap).comp
        ((ContinuousMap.id UnitAddCircle).prodMap μ) := by
    ext ⟨t, s⟩
    simp
  rw [torusClassHom_ofMul_mk_eq_singularHomologyMap φ q _ hq', hswept,
    ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_id_zsmul_addCircleProdFundamentalClass, map_zsmul]
  exact congrArg (n • ·) (torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hp').symm

/-- *The mapping-torus boundary of the torus class of a loop of seamed paths* is the class of its
loop of start points. For a loop {lean}`p` of {lean}`φ`-seamed paths at {lean}`γ`, parametrized by
the circle as {lean}`ℓ`, and the loop $`g : s \mapsto (\mathcal{l} s)(0)` of start points, with the
sign $`\varepsilon` = {name}`TauCeti.MappingTorus.torusWangSign` of the Wang boundary of the
parameter torus,
$`\varepsilon \cdot \partial(\operatorname{torusClassHom}(\varphi, \gamma, [p])) = g_*[S^1]`. -/
theorem torusWangSign_smul_wangδ_torusClassHom_ofMul_mk {γ : SeamedPath φ}
    (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) (g : C(UnitAddCircle, F))
    (hg : ∀ s, (ℓ s).val 0 = g s) :
    MappingTorus.torusWangSign • (MappingTorus.wangδ φ (ModuleCat.of ℤ ℤ) 1).hom
        (torusClassHom φ γ (Additive.ofMul ⟦p⟧)) =
      ContinuousMap.singularHomologyMap ℤ 1 g (AddCircle.fundamentalClass 1) := by
  rw [torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ]
  exact torusWangSign_smul_wangδ_singularHomologyMap_sectionFamily_comp_prodSwap φ ℓ g hg

/-- *The torus class of a loop of seamed paths under a map compatible with the sections.* Let
{lean}`e` map {lean}`φ`-seamed paths to {lean}`ψ`-seamed paths and $`E : Y_{\varphi} \to Y_{\psi}`
map the mapping tori, so that the free loop of the section of {lean}`e γ` is the image under
{lean}`E` of the free loop of the section of {lean}`γ`. Then the torus class of the image under
{lean}`e` of a loop of {lean}`φ`-seamed paths at {lean}`γ` is the image under {lean}`E` of the torus
class of the loop. -/
theorem torusClassHom_ofMul_map_of_sectionLoop {F' : Type} [TopologicalSpace F'] {ψ : F' ≃ₜ F'}
    (e : C(SeamedPath φ, SeamedPath ψ)) (E : C(MappingTorus φ, MappingTorus ψ))
    (he : ∀ γ, sectionLoop ψ (e γ) = E.comp (sectionLoop φ γ)) (γ : SeamedPath φ)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom ψ (e γ) (Additive.ofMul (HomotopyGroup.map e rfl a.toMul)) =
      ContinuousMap.singularHomologyMap ℤ 2 E (torusClassHom φ γ a) := by
  -- `e` followed by the free loop of the section is the free loop of the section followed by `E`.
  let P : C(C(Circle, MappingTorus φ), C(Circle, MappingTorus ψ)) :=
    ⟨E.comp, ContinuousMap.continuous_postcomp _⟩
  have hcomp : (sectionLoop ψ).comp e = P.comp (sectionLoop φ) := ContinuousMap.ext he
  have hmap : HomotopyGroup.map (sectionLoop ψ) rfl (HomotopyGroup.map e rfl a.toMul) =
      HomotopyGroup.map P (he γ).symm (HomotopyGroup.map (sectionLoop φ) rfl a.toMul) :=
    (HomotopyGroup.map_comp_apply _ _ _ _ _).trans <|
      (HomotopyGroup.map_congr hcomp _ _ _).trans (HomotopyGroup.map_comp_apply _ _ _ _ _).symm
  -- The basepoint proofs `rfl` are only type-correct at default transparency, so the goal is
  -- rewritten through `congrArg` rather than `rw`.
  refine (torusClassHom_apply ψ _ _).trans <|
    (congrArg (fun b ↦ freeLoopTorusClassHom (MappingTorus ψ) (sectionLoop ψ (e γ))
      (Additive.ofMul b)) hmap).trans ?_
  exact (freeLoopTorusClassHom_map E _ _).trans
    (congrArg (ContinuousMap.singularHomologyMap ℤ 2 E) (torusClassHom_apply φ γ a).symm)

/-- *The torus class of a reversed loop of seamed paths.* Reversing time turns a loop of
{lean}`φ`-seamed paths at {lean}`γ` into a loop of $`\varphi^{-1}`-seamed paths at the reversed path
$`\gamma^-` ({name}`TauCeti.SeamedPath.symmHomeomorph`). The torus that it sweeps out in
$`Y_{\varphi^{-1}}` is the image under the homeomorphism $`Y_{\varphi} \to Y_{\varphi^{-1}}`
({name}`TauCeti.MappingTorus.symmHomeomorph`) of the torus swept out by the loop, with the circle
coordinate of the sections reversed, so its torus class is the negative of the image of the torus
class of the loop. -/
theorem torusClassHom_symm_ofMul_map_symmHomeomorph (γ : SeamedPath φ)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom φ.symm (symmHomeomorph φ γ) (Additive.ofMul (HomotopyGroup.map
        (symmHomeomorph φ).toContinuousMap rfl a.toMul)) =
      -ContinuousMap.singularHomologyMap ℤ 2
        (MappingTorus.symmHomeomorph φ).toContinuousMap
        (torusClassHom φ γ a) := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn with | h p =>
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  -- The reversed loop is traced by the reversed circle of seamed paths.
  have hℓ' : ∀ t : unitInterval,
      ((symmHomeomorph φ).toContinuousMap.comp ℓ) (t : ℝ) =
        GenLoop.map (symmHomeomorph φ).toContinuousMap rfl p
          (fun _ ↦ t) := fun t ↦ by
    rw [ContinuousMap.comp_apply, hℓ, GenLoop.map_apply]
  -- Its swept torus is the swept torus of `ℓ` with the first circle reversed, carried to `Y_{φ⁻¹}`.
  have hswept : (sectionFamily φ.symm
      ((symmHomeomorph φ).toContinuousMap.comp ℓ)).comp
        ContinuousMap.prodSwap =
      ((MappingTorus.symmHomeomorph φ).toContinuousMap.comp
        ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap)).comp
          ((Homeomorph.neg UnitAddCircle).toContinuousMap.prodMap
            (ContinuousMap.id UnitAddCircle)) := by
    rw [sectionFamily_symmHomeomorph_comp]
    ext ⟨t, s⟩
    simp
  have hmap := torusClassHom_ofMul_mk_eq_singularHomologyMap φ.symm _ _ hℓ'
  rw [hswept, ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_neg_addCircleProdFundamentalClass, map_neg,
    ContinuousMap.singularHomologyMap_comp,
    ← torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ] at hmap
  -- The class of the image loop is the image of the class (`HomotopyGroup.map_mk`).
  exact hmap

/-- *The reflected loop, read loop coordinate first, sweeps the torus class.* Let {lean}`p` be a
loop of {lean}`φ`-seamed paths at {lean}`γ`, parametrized by the circle as {lean}`ℓ`, and
$`s \mapsto \mathcal{l} (-s)` the reflected circle. Its family of sections
$`(s, t) \mapsto mk \varphi (\mathcal{l} (-s) t) t`, on the parameter torus in the order $`(s, t)`,
carries the class of the parameter torus to the torus class of {lean}`p`, which reads the
unreflected loop in the order $`(t, s)`. The two parametrizations differ by the quarter turn
$`(s, t) \mapsto (t, -s)`, which preserves the class. -/
theorem singularHomologyMap_sectionFamily_comp_neg_eq_torusClassHom
    {γ : SeamedPath φ} (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) :
    ContinuousMap.singularHomologyMap ℤ 2
        (sectionFamily φ (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap))
        (addCircleProdFundamentalClass 1 1) =
      torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  have hmap : sectionFamily φ
      (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap) =
      ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap).comp
        ((ContinuousMap.prodSwap : C(UnitAddCircle × UnitAddCircle, _)).comp
          ((Homeomorph.neg UnitAddCircle).toContinuousMap.prodMap
            (ContinuousMap.id UnitAddCircle))) := by
    ext ⟨s, t⟩
    simp
  rw [hmap, ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodSwap_comp_prodMap_neg_addCircleProdFundamentalClass,
    torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ]

/-- *The reflected loop, read circle coordinate first, sweeps the opposite class.* For a loop
{lean}`p` of {lean}`φ`-seamed paths at {lean}`γ`, parametrized by the circle as {lean}`ℓ`, the
family of sections of the reflected circle $`s \mapsto \mathcal{l} (-s)`, read in the order
$`(t, s)` as $`(t, s) \mapsto mk \varphi (\mathcal{l} (-s) t) t`, carries the class of the parameter
torus to minus the torus class of {lean}`p`: it differs from the torus swept by {lean}`p` in this
order by the reflection $`(t, s) \mapsto (t, -s)`. -/
theorem singularHomologyMap_sectionFamily_comp_neg_comp_prodSwap_eq_neg_torusClassHom
    {γ : SeamedPath φ} (p : Ω^ (Fin 1) (SeamedPath φ) γ) (ℓ : C(UnitAddCircle, SeamedPath φ))
    (hℓ : ∀ t : unitInterval, ℓ (t : ℝ) = p (fun _ ↦ t)) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((sectionFamily φ
          (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap)).comp
            ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1) =
      -torusClassHom φ γ (Additive.ofMul ⟦p⟧) := by
  have hmap : (sectionFamily φ
      (ℓ.comp (Homeomorph.neg UnitAddCircle).toContinuousMap)).comp
        ContinuousMap.prodSwap =
      ((sectionFamily φ ℓ).comp ContinuousMap.prodSwap).comp
        ((ContinuousMap.id UnitAddCircle).prodMap
          (Homeomorph.neg UnitAddCircle).toContinuousMap) := by
    ext ⟨t, s⟩
    simp
  rw [hmap, ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_id_neg_addCircleProdFundamentalClass, map_neg,
    torusClassHom_ofMul_mk_eq_singularHomologyMap φ p ℓ hℓ]
  -- the two negations are taken in the same homology group, presented through the singular
  -- chains `singularChains ℤ` on the left and the singular homology functor on the right
  rfl

end TauCeti.SeamedPath
