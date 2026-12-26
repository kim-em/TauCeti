/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.FiberProd
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.FiberProd
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a lift of the orthonormal frame bundle by a principal bundle

Let $`s` be a lift of the orthonormal frame bundle of a real vector bundle $`E \to X` along a
homomorphism $`\rho` from $`G` to $`GL(\mathbb{R}^n)`, with principal $`G`-bundle $`P`, and let $`Q`
be a principal $`H`-bundle over $`X`. Given a continuous homomorphism $`\mu` from $`G \times H` to
$`G` with $`\rho \circ \mu = \rho \circ \operatorname{fst}`, the *twist* of $`s` by $`Q` along
$`\mu` ({forward}`TauCeti.OrthonormalFrameLift.twist`) is the lift along $`\rho` with principal
bundle

$`(P \times_X Q) \times_\mu G`,

the extension of structure group ({name}`TauCeti.OrthonormalFrameLift.extend`) of the fibre product
$`P \times_X Q` ({name}`TauCeti.OrthonormalFrameLift.fiberProd`) along $`\mu`. Since
$`\rho \circ \mu = \rho \circ \operatorname{fst}`, the frame map descends: the frame of
$`[(p, q), a]` is the frame of $`p` composed with $`\rho a`
({forward}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`).

The typical $`\mu` is multiplication by a central subgroup of $`G` acting trivially on
$`\mathbb{R}^n`: for a $`\mathrm{Spin}^c` structure, the central circle
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic")}`TauCeti.SpinCStructure.twist`),
and for a Spin structure, the central signs $`\{\pm 1\}`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Sign")}`TauCeti.SpinStructure.twist`).

Twisting is functorial in the lift and in $`Q` ({forward}`TauCeti.OrthonormalFrameLift.twistEquiv`).
When $`\mu (g, 1) = g`, twisting by the trivial bundle changes nothing
({forward}`TauCeti.OrthonormalFrameLift.twistTrivialEquiv`), by
$`[(p, h), a] \mapsto p \cdot \mu (1, h) a`. Twisting commutes with pullback along a continuous map
({forward}`TauCeti.OrthonormalFrameLift.twistPullbackEquiv`). An iterated twist
$`\operatorname{twist}(\operatorname{twist}(s, Q), Q')` is the extension of
$`(P \times_X Q) \times_X Q'` along $`\mu \circ (\mu \times id)`, so a continuous equivariant
frame-preserving map from $`(P \times_X Q) \times_X Q'` to a lift $`t` makes it equivalent to $`t`
({forward}`TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant`).

## Main definitions

* {forward}`TauCeti.OrthonormalFrameLift.twist`: the twist of a lift by a principal bundle.
* {forward}`TauCeti.OrthonormalFrameLift.twistEquiv`: the equivalence of twists induced by an
  equivalence of lifts and an equivalence of principal bundles.
* {forward}`TauCeti.OrthonormalFrameLift.twistTrivialEquiv`: the twist by the trivial bundle is
  equivalent to the lift.
* {forward}`TauCeti.OrthonormalFrameLift.twistPullbackEquiv`:
  $`\operatorname{twist}(g^* s, g^* Q) \simeq g^* \operatorname{twist}(s, Q)`.
* {forward}`TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant`: the equivalence of an
  iterated twist with a lift receiving an equivariant map from $`(P \times_X Q) \times_X Q'`.

## Main results

* {forward}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`,
  {forward}`TauCeti.OrthonormalFrameLift.toFrame_twist_inl`: the frame map of the twist.
* {forward}`TauCeti.OrthonormalFrameLift.fiberOrientation_twist`: when $`G` acts by transformations
  of positive determinant, twisting preserves the induced orientation.
* {forward}`TauCeti.OrthonormalFrameLift.twistEquiv_refl`,
  {forward}`TauCeti.OrthonormalFrameLift.twistEquiv_symm`,
  {forward}`TauCeti.OrthonormalFrameLift.twistEquiv_trans`: twisting respects identities, inverses
  and composites.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Chapter II,
  §1 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle MulOpposite TauCeti.PrincipalBundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {G : Type w} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

section General

variable (s : OrthonormalFrameLift F E n G ρ) {H : Type*} [Group H] [TopologicalSpace H]
  (Q : X → Type w) [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)

section Construction

variable [ContinuousMul G]

/-- The *twist of a lift by a principal bundle* {lean}`Q` along {lean}`μ : G × H →* G` with
$`\rho \circ \mu = \rho \circ \operatorname{fst}`: the lift along {lean}`ρ` with principal bundle
$`(P \times_X Q) \times_\mu G`, the extension of structure group of the fibre product of {name}`P`
and {lean}`Q` along {lean}`μ`. The frame of $`[(p, q), a]` is the frame of $`p` composed with
$`\rho a` ({forward}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). Its body is exposed so that
the fibre over $`x` of the principal bundle of the twist unfolds to the fibre of the extension
downstream. -/
@[expose]
noncomputable def twist : OrthonormalFrameLift F E n G ρ :=
  (s.fiberProd H Q).extend μ hμ hρμ hρn hρc

variable {Q}

/-- The principal bundle of the twist of {lean}`s` by {lean}`Q` is the extension of structure group
of the fibre product of the principal bundle of {lean}`s` with {lean}`Q` along {lean}`μ`. -/
@[simp]
theorem twist_P : (s.twist Q μ hμ hρμ hρn hρc).P = Extend (s.fiberProd H Q).P μ hμ :=
  (rfl)

/-- *The frame of $`[(p, q), a]`* in the twist of a lift by {lean}`Q` sends {lean}`v` to the frame
of {lean}`p` applied to {lean}`ρ a v`. -/
theorem toFrame_twist_mk (x : X) (p : s.P x) (q : Q x) (a : G) (v : Fin n → ℝ) :
    TotalSpace.mk' F ((s.twist Q μ hμ hρμ hρn hρc).toFrame
        ⟨x, Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a⟩).proj
        (((s.twist Q μ hμ hρμ hρn hρc).toFrame
          ⟨x, Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a⟩).frame
          (WithLp.toLp 2 v)) =
      TotalSpace.mk' F (s.toFrame ⟨x, p⟩).proj
        ((s.toFrame ⟨x, p⟩).frame (WithLp.toLp 2 (ρ a v))) :=
  (s.fiberProd H Q).toFrame_extend_mk _ _ _ _ _ x (FiberProd.mk p q) a v

/-- *The frame of $`[(p, q), 1]`* in the twist of a lift by {lean}`Q` is the frame of {lean}`p`. -/
@[simp]
theorem toFrame_twist_inl (x : X) (p : s.P x) (q : Q x) :
    (s.twist Q μ hμ hρμ hρn hρc).toFrame
        ⟨x, Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)⟩ =
      s.toFrame ⟨x, p⟩ :=
  (s.fiberProd H Q).toFrame_extend_inl _ _ _ _ _ x (FiberProd.mk p q)

/-- If {lean}`G` acts by transformations of positive determinant, *twisting preserves the induced
orientation*: the twist of {lean}`s` by a principal {lean}`H`-bundle {lean}`Q` induces the same
orientation of each fibre as {lean}`s`. So twisting acts on the lifts inducing a given orientation.
-/
theorem fiberOrientation_twist (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (s.twist Q μ hμ hρμ hρn hρc).fiberOrientation o x = s.fiberOrientation o x := by
  obtain ⟨p⟩ := s.nonempty_P x
  obtain ⟨q⟩ : Nonempty (Q x) := ⟨(FiberBundle.homeomorphAt H Q x).symm 1⟩
  let z : (s.twist Q μ hμ hρμ hρn hρc).P x := Extend.inl μ hμ (FiberProd.mk p q)
  -- The frame of `[(p, q), 1]` is the frame of `p`.
  have hframe : (s.twist Q μ hμ hρμ hρn hρc).frameAt z = s.frameAt p :=
    OrthonormalFrameBundle.mk_eq_mk_iff.1 <|
      ((s.twist Q μ hμ hρμ hρn hρc).toFrame_mk z).symm.trans <|
        (toFrame_twist_inl s μ hμ hρμ hρn hρc x p q).trans (s.toFrame_mk p)
  rw [(s.twist Q μ hμ hρμ hρn hρc).fiberOrientation_eq_map_frameAt hρ o z, hframe,
    s.fiberOrientation_eq_map_frameAt hρ o p]

end Construction

/-! ### Functoriality -/

section Functoriality

variable [IsTopologicalGroup G] {Q}
  {Q' : X → Type w} [TopologicalSpace (TotalSpace H Q')] [∀ x, TopologicalSpace (Q' x)]
  [FiberBundle H Q'] [∀ x, MulAction Hᵐᵒᵖ (Q' x)] [PrincipalBundle H Q']
  {Q'' : X → Type w} [TopologicalSpace (TotalSpace H Q'')] [∀ x, TopologicalSpace (Q'' x)]
  [FiberBundle H Q''] [∀ x, MulAction Hᵐᵒᵖ (Q'' x)] [PrincipalBundle H Q'']

/-- *Twisting is functorial*: an equivalence $`\varphi : s \simeq t` of lifts and an equivalence
$`\psi : Q \simeq Q'` of principal {lean}`H`-bundles induce an equivalence of twists
$`[(p, q), a] \mapsto [(\varphi p, \psi q), a]`. -/
noncomputable def twistEquiv {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') :
    (s.twist Q μ hμ hρμ hρn hρc).Equiv (t.twist Q' μ hμ hρμ hρn hρc) :=
  (φ.fiberProd ψ).extend μ hμ hρμ hρn hρc

@[simp]
theorem twistEquiv_toEquiv_mk {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') (x : X) (p : s.P x) (q : Q x) (a : G) :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).toEquiv x
        (Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a) =
      Extend.mk μ hμ (P := (t.fiberProd H Q').P)
        (FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q)) a :=
  (Equiv.extend_toEquiv_mk μ hμ hρμ hρn hρc (φ.fiberProd ψ) x _ a).trans
    (congrArg (fun z ↦ Extend.mk μ hμ (P := (t.fiberProd H Q').P) z a)
      (φ.fiberProd_toEquiv_mk ψ x p q))

@[simp]
theorem twistEquiv_toEquiv_inl {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') (x : X) (p : s.P x) (q : Q x) :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).toEquiv x
        (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) =
      Extend.inl μ hμ (P := (t.fiberProd H Q').P)
        (FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q)) :=
  (Equiv.extend_toEquiv_inl μ hμ hρμ hρn hρc (φ.fiberProd ψ) x _).trans
    (congrArg (Extend.inl μ hμ (P := (t.fiberProd H Q').P)) (φ.fiberProd_toEquiv_mk ψ x p q))

/-- Twisting by the identity equivalence of {lean}`s` and the identity of {lean}`Q` gives the
identity equivalence of the twist. -/
@[simp]
theorem twistEquiv_refl :
    twistEquiv μ hμ hρμ hρn hρc (Equiv.refl s) (PrincipalBundle.Equiv.refl H Q) =
      Equiv.refl (s.twist Q μ hμ hρμ hρn hρc) := by
  rw [twistEquiv, Equiv.fiberProd_refl]
  exact Equiv.extend_refl _ _ _ _ _ _

/-- The inverse of the twist by {lean}`φ` and {lean}`ψ` is the twist by the inverses of {lean}`φ`
and {lean}`ψ`. -/
@[simp]
theorem twistEquiv_symm {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).symm = twistEquiv μ hμ hρμ hρn hρc φ.symm ψ.symm := by
  rw [twistEquiv, twistEquiv, ← Equiv.fiberProd_symm φ ψ]
  exact (Equiv.extend_symm _ _ _ _ _ _).symm

/-- The composite of the twists by $`\varphi, \psi` and by $`\varphi', \psi'` is the twist by the
composites. -/
@[simp]
theorem twistEquiv_trans {s t u : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (φ' : t.Equiv u) (ψ : PrincipalBundle.Equiv H Q Q') (ψ' : PrincipalBundle.Equiv H Q' Q'') :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).trans (twistEquiv μ hμ hρμ hρn hρc φ' ψ') =
      twistEquiv μ hμ hρμ hρn hρc (φ.trans φ') (ψ.trans ψ') := by
  unfold twistEquiv
  rw [← Equiv.fiberProd_trans φ φ' ψ ψ']
  exact (Equiv.extend_trans _ _ _ _ _ _ _).symm

end Functoriality

end General

/-! ### The trivial bundle -/

section Trivial

variable [IsTopologicalGroup G] (s : OrthonormalFrameLift F E n G ρ)
  {H : Type w} [Group H] [TopologicalSpace H]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)
  (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)

include hμ₁ in
/-- *Twisting by the trivial bundle changes nothing*: if $`\mu (g, 1) = g`, the twist of a lift
{lean}`s` by the trivial principal {lean}`H`-bundle is equivalent to {lean}`s`, by
$`[(p, h), a] \mapsto p \cdot \mu (1, h) a`. -/
noncomputable def twistTrivialEquiv :
    (s.twist (Bundle.Trivial X H) μ hμ hρμ hρn hρc).Equiv s :=
  (s.fiberProd H (Bundle.Trivial X H)).extendEquivOfEquivariant μ hμ hρμ hρn hρc s
    (fun _ z ↦ op (μ (1, FiberProd.snd (P := s.P) (Q := Bundle.Trivial X H) z)) •
      FiberProd.fst (P := s.P) (Q := Bundle.Trivial X H) z)
    (fun x z g ↦ by
      obtain ⟨a, h⟩ := g
      -- `a μ (1, w h) = μ (1, w) μ (a, h)`, as both are `μ (a, w h)` because `a = μ (a, 1)`.
      have key (w : H) : a * μ (1, w * h) = μ (1, w) * μ (a, h) := by
        have ha : μ (a, 1) = a := DFunLike.congr_fun hμ₁ a
        rw [← map_mul, Prod.mk_mul_mk, one_mul]
        conv_lhs => rw [← ha]
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      rw [fiberProd_fst_smul, fiberProd_snd_smul, unop_op, smul_smul, smul_smul, ← op_mul,
        ← op_mul]
      exact congrArg (fun g ↦ op g • _) (key _))
    (by
      refine Continuous.totalSpaceMk_smul (G := G)
        (f := fun z : TotalSpace _ (FiberProd s.P (Bundle.Trivial X H)) ↦ z.proj)
        (p := fun z ↦ z.snd.fst) FiberProd.continuous_totalSpaceMk_fst ?_
      exact (hμ.comp (continuous_const.prodMk continuous_id)).comp
        (continuous_snd.comp ((Bundle.Trivial.homeomorphProd X H).continuous.comp
          FiberProd.continuous_totalSpaceMk_snd)))
    (fun x z ↦ s.toFrame_smul_of_map_eq_one
      ((DFunLike.congr_fun hρμ (1, _)).trans (map_one ρ)) x _)

@[simp]
theorem twistTrivialEquiv_toEquiv_mk (x : X) (p : s.P x) (h : H) (a : G) :
    (s.twistTrivialEquiv μ hμ hρμ hρn hρc hμ₁).toEquiv x
        (Extend.mk μ hμ (P := (s.fiberProd H (Bundle.Trivial X H)).P)
          (FiberProd.mk (Q := Bundle.Trivial X H) p h) a) =
      op a • op (μ (1, h)) • p :=
  extendEquivOfEquivariant_toEquiv_mk _ _ _ _ _ _ _ _ _ _ _ x _ a

@[simp]
theorem twistTrivialEquiv_toEquiv_inl (x : X) (p : s.P x) (h : H) :
    (s.twistTrivialEquiv μ hμ hρμ hρn hρc hμ₁).toEquiv x
        (Extend.inl μ hμ (P := (s.fiberProd H (Bundle.Trivial X H)).P)
          (FiberProd.mk (Q := Bundle.Trivial X H) p h)) =
      op (μ (1, h)) • p :=
  extendEquivOfEquivariant_toEquiv_inl _ _ _ _ _ _ _ _ _ _ _ x _

end Trivial

/-! ### Pullback -/

section Pullback

variable (s : OrthonormalFrameLift F E n G ρ) {H : Type*} [Group H] [TopologicalSpace H]
  {Q : X → Type w} [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- *The frame of $`[(p, q), 1]`* in the pullback of the twist of a lift {lean}`s` by {lean}`Q` is
the frame of {lean}`p` in the pullback of {lean}`s`. -/
@[simp]
theorem toFrame_pullback_twist_inl [ContinuousMul G] (g : K) (y : Y) (p : s.P (g y))
    (q : Q (g y)) :
    ((s.twist Q μ hμ hρμ hρn hρc).pullback g).toFrame
        ⟨y, Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)⟩ =
      (s.pullback g).toFrame ⟨y, p⟩ :=
  ((s.fiberProd H Q).toFrame_pullback_extend_inl _ _ _ _ _ g y (FiberProd.mk p q)).trans
    (s.toFrame_pullback_fiberProd_mk g y p q)

variable [IsTopologicalGroup G] [∀ x, Nonempty (Q x)]

/-- *Twisting commutes with pullback*: for a continuous map $`g : Y \to X`,
$`\operatorname{twist}(g^* s, g^* Q) \simeq g^* \operatorname{twist}(s, Q)`. Over $`y`, both
principal bundles are $`(P_{g(y)} \times Q_{g(y)}) \times_\mu G`, and the equivalence is
$`[(p, q), a] \mapsto [(p, q), a]`. Mathlib's {name}`FiberBundle.pullback` asks for nonempty fibres
of {lean}`Q` to pull it back. -/
noncomputable def twistPullbackEquiv (g : K) :
    ((s.pullback g).twist ((g : Y → X) *ᵖ Q) μ hμ hρμ hρn hρc).Equiv
      ((s.twist Q μ hμ hρμ hρn hρc).pullback g) :=
  ((fiberProdPullbackEquiv (H := H) (Q := Q) s g).extend μ hμ _ _ _).trans
    ((s.fiberProd H Q).extendPullbackEquiv _ _ _ _ _ g)

/-- The equivalence $`\operatorname{twist}(g^* s, g^* Q) \simeq g^* \operatorname{twist}(s, Q)`
sends $`[(p, q), a]` to $`[(p, q), a]`. -/
theorem twistPullbackEquiv_toEquiv_mk (g : K) (y : Y) (p : s.P (g y)) (q : Q (g y)) (a : G) :
    (s.twistPullbackEquiv (Q := Q) μ hμ hρμ hρn hρc g).toEquiv y
        (Extend.mk μ hμ (P := ((s.pullback g).fiberProd H ((g : Y → X) *ᵖ Q)).P)
          (FiberProd.mk p q) a) =
      Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a := by
  unfold twistPullbackEquiv
  refine (DFunLike.congr_fun (Equiv.trans_toEquiv _ _ y) _).trans ?_
  refine (congrArg (((s.fiberProd H Q).extendPullbackEquiv _ _ _ _ _ g).toEquiv y)
    ((Equiv.extend_toEquiv_mk _ _ _ _ _ _ y _ a).trans ?_)).trans
      ((s.fiberProd H Q).extendPullbackEquiv_toEquiv_mk _ _ _ _ _ g y _ a)
  exact congrArg (Extend.mk _ _ · a) (fiberProdPullbackEquiv_toEquiv_mk s g y p q)

/-- The equivalence $`\operatorname{twist}(g^* s, g^* Q) \simeq g^* \operatorname{twist}(s, Q)`
sends $`[(p, q), 1]` to $`[(p, q), 1]`. -/
theorem twistPullbackEquiv_toEquiv_inl (g : K) (y : Y) (p : s.P (g y)) (q : Q (g y)) :
    (s.twistPullbackEquiv (Q := Q) μ hμ hρμ hρn hρc g).toEquiv y
        (Extend.inl μ hμ (P := ((s.pullback g).fiberProd H ((g : Y → X) *ᵖ Q)).P)
          (FiberProd.mk p q)) =
      Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) :=
  (congrArg _ (Extend.inl_def _ _ _)).trans
    ((s.twistPullbackEquiv_toEquiv_mk (Q := Q) μ hμ hρμ hρn hρc g y p q 1).trans
      (Extend.inl_def _ _ _).symm)

end Pullback

/-! ### Twisting twice -/

section Twice

variable [IsTopologicalGroup G] (s : OrthonormalFrameLift F E n G ρ)
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {Q Q' : X → Type w} [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  [TopologicalSpace (TotalSpace H Q')] [∀ x, TopologicalSpace (Q' x)]
  [FiberBundle H Q'] [∀ x, MulAction Hᵐᵒᵖ (Q' x)] [PrincipalBundle H Q']
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
include hρμ in
/-- $`\mu \times id` lifts the double first projection along the vector action. -/
private theorem comp_fst_comp_prodMap_eq :
    (ρ.comp (MonoidHom.fst G H)).comp (μ.prodMap (MonoidHom.id H)) =
      (ρ.comp (MonoidHom.fst G H)).comp (MonoidHom.fst (G × H) H) :=
  MonoidHom.ext fun g ↦ DFunLike.congr_fun hρμ g.1

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
include hρμ in
/-- The composite $`\mu \circ (\mu \times id)` lifts the double first projection along the vector
action. -/
private theorem comp_comp_prodMap_eq :
    ρ.comp (μ.comp (μ.prodMap (MonoidHom.id H))) =
      (ρ.comp (MonoidHom.fst G H)).comp (MonoidHom.fst (G × H) H) :=
  MonoidHom.ext fun g ↦
    (DFunLike.congr_fun hρμ (μ.prodMap (MonoidHom.id H) g)).trans (DFunLike.congr_fun hρμ g.1)

/-- *Comparing a twice-twisted lift with a lift* {lean}`t` along {lean}`ρ`: a continuous
frame-preserving map {lean}`f` from $`(P \times_X Q) \times_X Q'` to the principal bundle of
{lean}`t`, equivariant along $`\mu \circ (\mu \times \operatorname{id})`, a homomorphism from
$`(G \times H) \times H` to $`G`, gives
$`\operatorname{twist}(\operatorname{twist}(s, Q), Q') \simeq t`, by
$`[([(p, q), a], q'), b] \mapsto f ((p, q), q') \cdot \mu (a, 1) b`
({forward}`TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant_toEquiv_mk`). It is assembled
from {name}`TauCeti.OrthonormalFrameLift.extendFiberProdEquiv`,
{name}`TauCeti.OrthonormalFrameLift.extendCompEquiv` and
{name}`TauCeti.OrthonormalFrameLift.extendEquivOfEquivariant`. -/
noncomputable def twistTwistEquivOfEquivariant (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, ((s.fiberProd H Q).fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : (G × H) × H),
      f x (op g • z) = op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = ((s.fiberProd H Q).fiberProd H Q').toFrame ⟨x, z⟩) :
    ((s.twist Q μ hμ hρμ hρn hρc).twist Q' μ hμ hρμ hρn hρc).Equiv t :=
  (((s.fiberProd H Q).extendFiberProdEquiv Q' μ hμ hρμ hρn hρc).symm.extend μ hμ hρμ hρn
    hρc).trans <|
  (((s.fiberProd H Q).fiberProd H Q').extendCompEquiv
    (ρ' := ρ.comp (MonoidHom.fst G H))
    (μ.prodMap (MonoidHom.id H)) (hμ.prodMap continuous_id)
    (comp_fst_comp_prodMap_eq μ hρμ) (fun k v ↦ hρn k.1 v) (fun v ↦ (hρc v).comp continuous_fst)
    μ hμ hρμ hρn hρc).symm.trans <|
  ((s.fiberProd H Q).fiberProd H Q').extendEquivOfEquivariant
    (μ.comp (μ.prodMap (MonoidHom.id H))) (hμ.comp (hμ.prodMap continuous_id))
    (comp_comp_prodMap_eq μ hρμ) hρn hρc t f hf hfc hff

/-- The equivalence $`\operatorname{twist}(\operatorname{twist}(s, Q), Q') \simeq t` induced by
{lean}`f` sends $`[([(p, q), a], q'), b]` to $`f ((p, q), q') \cdot \mu (a, 1) b`. -/
@[simp]
theorem twistTwistEquivOfEquivariant_toEquiv_mk (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, ((s.fiberProd H Q).fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : (G × H) × H),
      f x (op g • z) = op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = ((s.fiberProd H Q).fiberProd H Q').toFrame ⟨x, z⟩)
    (x : X) (p : s.P x) (q : Q x) (q' : Q' x) (a b : G) :
    (s.twistTwistEquivOfEquivariant μ hμ hρμ hρn hρc t f hf hfc hff).toEquiv x
        (Extend.mk μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a) q') b) =
      op (μ (a, 1) * b) • f x (FiberProd.mk (FiberProd.mk p q) q') := by
  -- `rw` and `simp` cannot see through the fibres of the iterated twist, so the values of the
  -- three equivalences composed in `twistTwistEquivOfEquivariant` are computed one at a time and
  -- chained by `TauCeti.OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq`.
  unfold twistTwistEquivOfEquivariant
  apply Equiv.trans_toEquiv_apply_of_eq
  · exact (Equiv.extend_toEquiv_mk _ _ _ _ _ _ x _ b).trans
      (congrArg (Extend.mk μ hμ · b) (Equiv.symm_toEquiv_apply_of_eq _
        (((s.fiberProd H Q).extendFiberProdEquiv_toEquiv_mk Q' μ hμ hρμ hρn hρc x
          (FiberProd.mk p q) q' a 1).trans (congrArg _ (one_smul _ q')))))
  apply Equiv.trans_toEquiv_apply_of_eq
  · exact extendCompEquiv_symm_toEquiv_mk_mk ..
  · exact extendEquivOfEquivariant_toEquiv_mk ..

/-- The equivalence $`\operatorname{twist}(\operatorname{twist}(s, Q), Q') \simeq t` induced by
{lean}`f` sends $`[([(p, q), 1], q'), 1]` to $`f((p, q), q')`. -/
@[simp]
theorem twistTwistEquivOfEquivariant_toEquiv_inl (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, ((s.fiberProd H Q).fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : (G × H) × H),
      f x (op g • z) = op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = ((s.fiberProd H Q).fiberProd H Q').toFrame ⟨x, z⟩)
    (x : X) (p : s.P x) (q : Q x) (q' : Q' x) :
    (s.twistTwistEquivOfEquivariant μ hμ hρμ hρn hρc t f hf hfc hff).toEquiv x
        (Extend.inl μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) q')) =
      f x (FiberProd.mk (FiberProd.mk p q) q') := by
  -- `rw [Extend.inl_def]` cannot see the classes `[_, 1]` through the fibres of the iterated
  -- twist, so they are unfolded to `Extend.mk _ 1` by an explicit equation.
  have h : Extend.inl μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
      (FiberProd.mk (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) q') =
    Extend.mk μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
      (FiberProd.mk (Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) 1) q') 1 :=
    (Extend.inl_def μ hμ _).trans (congrArg (fun y ↦ Extend.mk μ hμ
      (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P) (FiberProd.mk y q') 1)
      (Extend.inl_def μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)))
  rw [h, twistTwistEquivOfEquivariant_toEquiv_mk, Prod.mk_one_one, map_one, one_mul, op_one,
    one_smul]

end Twice

end OrthonormalFrameLift

end TauCeti
