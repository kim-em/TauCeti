/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist
import TauCeti.Algebra.Group.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# A twist fixes a lift only when the twisting bundle is trivial

Let $`s` be a lift of the orthonormal frame bundle of a real vector bundle $`E \to X` along a monoid
homomorphism $`\rho` from $`G` to $`\operatorname{GL}(\mathbb{R}^n)`, with principal $`G`-bundle
$`P`, and let $`\mu : G \times H \to G` be a continuous homomorphism with
$`\rho \circ \mu = \rho \circ \operatorname{fst}` and $`\mu (g, 1) = g`. Write
$`\iota h = \mu (1, h)`; it is central in $`G`, since $`(1, h)` commutes with every $`(g, 1)`.
Suppose that $`\iota` identifies $`H` with the kernel of $`\rho`: every $`g` with $`\rho g = 1` is
some $`\iota h`, and $`\iota` is a topological embedding. For the multiplication
$`\operatorname{Spin}^c(n) \times \operatorname{U}(1) \to \operatorname{Spin}^c(n)` by the central
circle and for the multiplication
$`\operatorname{Spin}(n) \times \mathbb{Z}/2 \to \operatorname{Spin}(n)` by the central signs these
are the facts that the kernel of the map to $`\operatorname{SO}(n)` is the central circle,
respectively $`\{\pm 1\}`.

This file shows that the twist $`\operatorname{twist}(s, Q)` of $`s` by a principal $`H`-bundle $`Q`
({name}`TauCeti.OrthonormalFrameLift.twist`), with principal bundle $`(P \times_X Q) \times_\mu G`,
is equivalent to $`s` exactly when $`Q` has a global trivialization
({forward}`TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_self_iff`). For the action of principal
$`H`-bundles on equivalence classes of lifts by twisting, this says that the stabilizer of every
class is the class of the trivial bundle.

*The section of an equivalence.* An equivalence $`\varphi : \operatorname{twist}(s, Q) \simeq s` of
lifts preserves frames, so for $`p \in P_x` and $`q \in Q_x` the point $`\varphi [(p, q), 1]` has
the frame of $`p`. It is therefore $`p \cdot \iota w` for some $`w \in H`, by the injectivity of
frames ({name}`TauCeti.OrthonormalFrameLift.toFrame_smul_eq_self_iff`), and replacing $`q` by
$`q \cdot w^{-1}` gives $`\varphi [(p, q \cdot w^{-1}), 1] = p`. Since $`\iota` is central and
injective, the point $`q` of $`Q_x` with $`\varphi [(p, q), 1] = p` exists, is unique and does not
depend on $`p`: it is the value at $`x` of the *section of $`\varphi`*
({forward}`TauCeti.OrthonormalFrameLift.Equiv.twistSection`,
{forward}`TauCeti.OrthonormalFrameLift.Equiv.toEquiv_inl_mk_eq_self_iff`).

*Continuity.* On the total space of $`P \times_X Q`, the element $`\iota w` is the division of $`p`
by $`\varphi [(p, q), 1]`, a continuous function of $`(p, q)`, and $`\iota` is an embedding, so $`w`
is continuous too, and so is the value $`q \cdot w^{-1}` of the section over the base point of
$`(p, q)`. The projection of $`P \times_X Q` onto $`X` is a quotient map, so the section is
continuous ({forward}`TauCeti.OrthonormalFrameLift.Equiv.continuous_twistSection`), and it
trivializes $`Q` ({forward}`TauCeti.OrthonormalFrameLift.Equiv.twistGlobalTrivialization`).
Conversely, a global trivialization identifies $`Q` with the trivial bundle, by which twisting
changes nothing ({name}`TauCeti.OrthonormalFrameLift.twistTrivialEquiv`).

## Main definitions

* {forward}`TauCeti.OrthonormalFrameLift.Equiv.twistSection`: the section of $`Q` determined by an
  equivalence $`\operatorname{twist}(s, Q) \simeq s`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.twistGlobalTrivialization`: the global trivialization
  of $`Q` given by that section.

## Main results

* {forward}`TauCeti.OrthonormalFrameLift.Equiv.toEquiv_inl_mk_eq_self_iff`:
  $`\varphi [(p, q), 1] = p` exactly when $`q` is the value of the section of $`\varphi`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.continuous_twistSection`: the section is continuous.
* {forward}`TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_self_iff`:
  $`\operatorname{twist}(s, Q) \simeq s` exactly when $`Q` has a global trivialization.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle MulOpposite TauCeti.PrincipalBundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {s : OrthonormalFrameLift F E n G ρ}
  {H : Type w} [Group H] [TopologicalSpace H]
  {Q : X → Type w} [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  {μ : G × H →* G} {hμ : Continuous μ} {hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H)}
  {hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖}
  {hρc : ∀ v, Continuous fun g ↦ ρ g v}

namespace Equiv

variable (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s)

/-- The points {lean}`q` of the fibre of {lean}`Q` over {lean}`x` with $`\varphi [(p, q), 1] = p`
for every $`p` in the fibre of {name}`P`, among which the section of {lean}`φ` chooses its value at
{lean}`x`. -/
private def IsTwistSectionPoint {x : X} (q : Q x) : Prop :=
  ∀ p : s.P x, φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) = p

/-- The *section of an equivalence* $`\varphi : \operatorname{twist}(s, Q) \simeq s` of lifts: over
{lean}`x`, the point $`q` of the fibre of {lean}`Q` with $`\varphi [(p, q), 1] = p` for every $`p`
in the fibre of {name}`P`. Such a point exists and is unique when $`\mu (1, \cdot)` identifies
{lean}`H` with the kernel of {lean}`ρ`
({forward}`TauCeti.OrthonormalFrameLift.Equiv.toEquiv_inl_mk_eq_self_iff`). -/
def twistSection (x : X) : Q x :=
  haveI : Nonempty (Q x) := ⟨(FiberBundle.homeomorphAt H Q x).symm 1⟩
  Classical.epsilon (φ.IsTwistSectionPoint (x := x))

/-- The point $`\varphi [(p, q), 1]` is $`p \cdot d`, for $`d` the division of {lean}`p` by it. -/
private theorem toEquiv_inl_mk_eq_smul {x : X} (p : s.P x) (q : Q x) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) =
      op (division G p
        (φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)))) • p :=
  (smul_division p _).symm

/-- The point $`\varphi [(p, q), 1]` has the frame of {lean}`p`, so it differs from {lean}`p` by an
element of the kernel of {lean}`ρ`. -/
private theorem map_division_toEquiv_inl_mk {x : X} (p : s.P x) (q : Q x) :
    ρ (division G p
      (φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)))) = 1 := by
  rw [← s.toFrame_smul_eq_self_iff p, ← toEquiv_inl_mk_eq_smul]
  exact (φ.toFrame_map x _).trans (toFrame_twist_inl s μ hμ hρμ hρn hρc x p q)

/-- Acting on $`(p, q)` by $`(g, h)` acts on $`\varphi [(p, q), 1]` by {lean}`μ (g, h)`. -/
private theorem toEquiv_inl_mk_smul_smul {x : X} (p : s.P x) (q : Q x) (g : G) (h : H) :
    φ.toEquiv x
        (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk (op g • p) (op h • q))) =
      op (μ (g, h)) •
        φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) :=
  (congrArg (φ.toEquiv x)
    (Extend.inl_smul μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) (g, h))).trans
    (φ.map_smul x _ _)

/-- Replacing {lean}`p` by $`p \cdot g` in $`\varphi [(p, q), 1]` multiplies it by {lean}`g` on the
right, when {lean}`μ (g, 1) = g`. -/
private theorem toEquiv_inl_mk_smul_left (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)
    {x : X} (p : s.P x) (q : Q x) (g : G) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk (op g • p) q)) =
      op g • φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) := by
  have h := φ.toEquiv_inl_mk_smul_smul p q g 1
  rwa [op_one, one_smul, MonoidHom.apply_mk_one_of_comp_inl_eq_id hμ₁] at h

/-- Replacing {lean}`q` by $`q \cdot h` in $`\varphi [(p, q), 1]` multiplies it by {lean}`μ (1, h)`
on the right. -/
private theorem toEquiv_inl_mk_smul_right {x : X} (p : s.P x) (q : Q x) (h : H) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p (op h • q))) =
      op (μ (1, h)) •
        φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) := by
  have h' := φ.toEquiv_inl_mk_smul_smul p q 1 h
  rwa [op_one, one_smul] at h'

/-- Moving {lean}`q` by $`w^{-1}`, for {lean}`μ (1, w)` the division of {lean}`p` by
$`\varphi [(p, q), 1]`, gives a point $`q'` with $`\varphi [(p, q'), 1] = p`. -/
private theorem toEquiv_inl_mk_smul_inv {x : X} (p : s.P x) (q : Q x) {w : H}
    (hw : μ (1, w) =
      division G p (φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)))) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p (op w⁻¹ • q))) =
      p := by
  have h1 : μ (1, w) * μ (1, w⁻¹) = 1 := by
    simpa only [MonoidHom.comp_apply, MonoidHom.inr_apply] using
      map_mul_eq_one (μ.comp (MonoidHom.inr G H)) (mul_inv_cancel w)
  rw [toEquiv_inl_mk_smul_right, toEquiv_inl_mk_eq_smul, ← hw, smul_smul, ← op_mul, h1, op_one,
    one_smul]

variable (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)
  (hker : ∀ g, ρ g = 1 → ∃ h, μ (1, h) = g)

include hμ₁ in
/-- If $`\varphi [(p, q), 1] = p` for one {lean}`p` in the fibre of {name}`P`, then for every
{lean}`p'` in it. -/
private theorem forall_toEquiv_inl_mk_eq_self {x : X} {p : s.P x} {q : Q x}
    (h : φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) = p)
    (p' : s.P x) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p' q)) = p' := by
  rw [← smul_division (G := G) p p', toEquiv_inl_mk_smul_left φ hμ₁, h]

include hμ₁ hker in
/-- *The section of an equivalence $`\varphi : \operatorname{twist}(s, Q) \simeq s`*:
$`\varphi [(p, q), 1] = p` for every {lean}`p` in the fibre of {name}`P` over {lean}`x`, at the
value $`q` of the section of {lean}`φ` at {lean}`x`. -/
theorem toEquiv_inl_mk_twistSection {x : X} (p : s.P x) :
    φ.toEquiv x
        (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p (φ.twistSection x))) = p := by
  obtain ⟨q⟩ : Nonempty (Q x) := ⟨(FiberBundle.homeomorphAt H Q x).symm 1⟩
  obtain ⟨w, hw⟩ := hker _ (φ.map_division_toEquiv_inl_mk p q)
  exact Classical.epsilon_spec (p := φ.IsTwistSectionPoint)
    ⟨op w⁻¹ • q, φ.forall_toEquiv_inl_mk_eq_self hμ₁ (φ.toEquiv_inl_mk_smul_inv p q hw)⟩ p

include hμ₁ hker in
/-- *The section of an equivalence $`\varphi : \operatorname{twist}(s, Q) \simeq s` is characterized
by {lean}`φ`*: for {lean}`p` and {lean}`q` over {lean}`x`, $`\varphi [(p, q), 1] = p` exactly when
{lean}`q` is the value at {lean}`x` of the section of {lean}`φ`, when $`\mu (1, \cdot)` is
injective. -/
theorem toEquiv_inl_mk_eq_self_iff (hinj : Function.Injective fun h ↦ μ (1, h)) {x : X}
    (p : s.P x) (q : Q x) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) = p ↔
      q = φ.twistSection x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ φ.toEquiv_inl_mk_twistSection hμ₁ hker p⟩
  have hd := φ.toEquiv_inl_mk_smul_right p (φ.twistSection x)
    (division H (φ.twistSection x) q)
  rw [smul_division, h, φ.toEquiv_inl_mk_twistSection hμ₁ hker, eq_comm, smul_eq_self_iff] at hd
  have h1 : μ (1, division H (φ.twistSection x) q) = μ (1, 1) :=
    hd.trans (by rw [Prod.mk_one_one, map_one])
  rw [← smul_division (G := H) (φ.twistSection x) q, hinj h1, op_one, one_smul]

include hμ₁ hker in
/-- *The section of an equivalence $`\varphi : \operatorname{twist}(s, Q) \simeq s` is continuous*,
when $`\mu (1, \cdot)` is a topological embedding of the topological group {lean}`H`. -/
theorem continuous_twistSection [IsTopologicalGroup H]
    (hι : Topology.IsEmbedding fun h ↦ μ (1, h)) :
    Continuous fun x ↦ TotalSpace.mk' H x (φ.twistSection x) := by
  -- On the total space of `P ×_X Q`, `μ (1, W z)` is the division of `z.fst` by `φ [z, 1]`.
  set D : TotalSpace (G × H) (FiberProd s.P Q) → G := fun z ↦
    division G z.snd.fst (φ.toEquiv z.proj (Extend.inl μ hμ (P := (s.fiberProd H Q).P) z.snd))
  have hD : Continuous D :=
    Continuous.division (f := TotalSpace.proj) FiberProd.continuous_totalSpaceMk_fst
      (φ.continuous_toFun.comp (Extend.continuous_inl (FiberProd s.P Q) μ hμ))
  have hmem (z : TotalSpace (G × H) (FiberProd s.P Q)) : ∃ h, μ (1, h) = D z := by
    refine hker _ ?_
    simpa only [D, FiberProd.mk_fst_snd] using
      φ.map_division_toEquiv_inl_mk z.snd.fst z.snd.snd
  choose W hW using hmem
  have hWc : Continuous W := hι.continuous_iff.2 (by simpa only [Function.comp_def, hW] using hD)
  -- The section over the base point of `z` is `z.snd • (W z)⁻¹`.
  have key (z : TotalSpace (G × H) (FiberProd s.P Q)) :
      φ.twistSection z.proj = op (W z)⁻¹ • z.snd.snd := by
    refine ((φ.toEquiv_inl_mk_eq_self_iff hμ₁ hker hι.injective z.snd.fst _).1 ?_).symm
    refine φ.toEquiv_inl_mk_smul_inv z.snd.fst z.snd.snd ?_
    simpa only [D, FiberProd.mk_fst_snd] using hW z
  refine (FiberBundle.isQuotientMap_proj (G × H) (FiberProd s.P Q)).continuous_iff.2 ?_
  simpa only [Function.comp_def, key, Pi.inv_apply] using
    Continuous.totalSpaceMk_smul (f := TotalSpace.proj) FiberProd.continuous_totalSpaceMk_snd
      hWc.inv

/-- The *global trivialization of {lean}`Q` given by an equivalence
$`\varphi : \operatorname{twist}(s, Q) \simeq s`*, whose section is the section of {lean}`φ`
({forward}`TauCeti.OrthonormalFrameLift.Equiv.sectionValue_twistGlobalTrivialization`). -/
def twistGlobalTrivialization [IsTopologicalGroup H]
    (hι : Topology.IsEmbedding fun h ↦ μ (1, h)) : GlobalTrivialization H Q :=
  GlobalTrivialization.ofSection φ.twistSection (φ.continuous_twistSection hμ₁ hker hι)

@[simp]
theorem sectionValue_twistGlobalTrivialization [IsTopologicalGroup H]
    (hι : Topology.IsEmbedding fun h ↦ μ (1, h)) (x : X) :
    (φ.twistGlobalTrivialization hμ₁ hker hι).sectionValue x = φ.twistSection x :=
  GlobalTrivialization.sectionValue_ofSection _ _ x

end Equiv

variable (s Q μ hμ hρμ hρn hρc) in
/-- *Twisting fixes a lift only by a trivial bundle.* Let {lean}`μ : G × H →* G` satisfy
$`\mu (g, 1) = g`, and let $`\mu (1, \cdot)` be a topological embedding of the topological group
{lean}`H` onto the kernel of {lean}`ρ`. Then the twist of a lift {lean}`s` by a principal
{lean}`H`-bundle {lean}`Q` is equivalent to {lean}`s` exactly when {lean}`Q` has a global
trivialization: twisting fixes the class of {lean}`s` only by the class of the trivial bundle. -/
theorem nonempty_twist_equiv_self_iff [IsTopologicalGroup H]
    (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)
    (hker : ∀ g, ρ g = 1 → ∃ h, μ (1, h) = g) (hι : Topology.IsEmbedding fun h ↦ μ (1, h)) :
    Nonempty ((s.twist Q μ hμ hρμ hρn hρc).Equiv s) ↔ Nonempty (GlobalTrivialization H Q) :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.twistGlobalTrivialization hμ₁ hker hι⟩, fun ⟨τ⟩ ↦
    ⟨(twistEquiv μ hμ hρμ hρn hρc (Equiv.refl s) τ.toPrincipalEquiv).trans
      (s.twistTrivialEquiv μ hμ hρμ hρn hρc hμ₁)⟩⟩

end OrthonormalFrameLift

end TauCeti
