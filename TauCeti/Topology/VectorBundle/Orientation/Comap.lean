/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Analysis.Normed.Module.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting orientations along fibrewise isomorphisms

Let $`E' \to B'` and $`E \to B` be real vector bundles with model fibres $`F'` and $`F`, let
$`g : B' \to B` be a continuous map, and let $`\varphi b' : E'_{b'} \simeq E_{g b'}` be a family of
continuous linear equivalences whose total-space map $`v \mapsto (g(\pi(v)), \varphi(\pi(v))(v))` is
continuous. An orientation $`o` of $`E` then transports to the orientation $`\varphi^* o` of $`E'`
that orients the fibre over $`b'` as the pull-back of $`o(g(b'))` along $`\varphi b'`
({forward}`TauCeti.VectorBundleOrientation.comap`): it is the unique family of fibre orientations
that $`\varphi` carries to $`o` ({forward}`TauCeti.VectorBundleOrientation.map_comap_apply`,
{forward}`TauCeti.VectorBundleOrientation.eq_comap_iff`).

These fibre orientations vary continuously because, read in linear trivializations of $`E'` and
$`E`, the fibrewise isomorphism is a continuous family of linear maps $`F' \to F`
({name}`TauCeti.continuousOn_continuousLinearMapAt_comp_symmL`), and near a base point such a family
transports orientations as its value at that point does
({name}`Orientation.eventually_map_eq_map_of_continuousAt`). So near $`b'`, $`\varphi` carries the
orientations that a trivialization of $`E'` reads alike to orientations that a trivialization of
$`E` reads alike ({forward}`TauCeti.VectorBundleOrientation.eventually_mapOrientation_map_eq`).

Transport along the identity is the identity ({forward}`TauCeti.VectorBundleOrientation.comap_id`),
along a composite it is the composite of the transports
({forward}`TauCeti.VectorBundleOrientation.comap_comp`), and it commutes with reindexing
({forward}`TauCeti.VectorBundleOrientation.comap_reindex`).

The pullback of an orientation along a continuous map of bases
({name}`TauCeti.VectorBundleOrientation.pullback`) is the case where $`E'` is the pullback bundle
and every $`\varphi b'` is the identity
({forward}`TauCeti.VectorBundleOrientation.comap_refl_eq_pullback`). The Thom and Euler classes of
transported orientations are computed in
{module -checked}`TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv`.

## Main definitions

* {forward}`TauCeti.VectorBundleOrientation.comap`: the transport of an orientation along a
  fibrewise isomorphism of vector bundles.

## Main results

* {forward}`TauCeti.VectorBundleOrientation.eventually_mapOrientation_map_eq`: read in
  trivializations, a fibrewise isomorphism transports orientations locally constantly.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (oriented vector bundles and orientation-preserving bundle maps).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Topology

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type*} [TopologicalSpace B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {ι : Type*} [Fintype ι] {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}

namespace VectorBundleOrientation

omit [VectorBundle ℝ F E] [VectorBundle ℝ F' E'] in
/-- *A fibrewise isomorphism transports orientations locally constantly in trivializations.* Let
{lean}`e'` and {lean}`e` be linear trivializations of {lean}`E'` and {lean}`E`, with {lean}`b'` in
the base set of {lean}`e'` and {lean}`g b'` in that of {lean}`e`, and let {lean}`o'` be an
orientation of $`E'_{b'}`. Near {lean}`b'`, every orientation of a fibre $`E'_x` that {lean}`e'`
reads as it reads {lean}`o'` is carried by $`\varphi x` to an orientation that {lean}`e` reads as it
reads the image of {lean}`o'` under {lean}`φ b'`. Read in {lean}`e'` and {lean}`e`, {lean}`φ` is a
continuous family of linear isomorphisms $`F' \to F`
({name}`TauCeti.continuousOn_continuousLinearMapAt_comp_symmL`), and such a family transports
orientations near a point as its value at that point does
({name}`Orientation.eventually_map_eq_map_of_continuousAt`). -/
theorem eventually_mapOrientation_map_eq (hι : Fintype.card ι = finrank ℝ F')
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (e' : Trivialization F' (π F' E'))
    [e'.IsLinear ℝ] {b' : B'} (hb' : b' ∈ e'.baseSet) (hb : g b' ∈ e.baseSet)
    (o' : Orientation ℝ (E' b') ι) :
    ∀ᶠ x in 𝓝 b', ∀ (hx' : x ∈ e'.baseSet) (hx : g x ∈ e.baseSet) (o : Orientation ℝ (E' x) ι),
      e'.mapOrientation ι hx' o = e'.mapOrientation ι hb' o' →
        e.mapOrientation ι hx (Orientation.map ι (φ x).toLinearEquiv o) =
          e.mapOrientation ι hb (Orientation.map ι (φ b').toLinearEquiv o') := by
  -- The fibrewise isomorphism over `x`, read in `e'` and `e`.
  let T (x : B') (hx' : x ∈ e'.baseSet) (hx : g x ∈ e.baseSet) : F' ≃L[ℝ] F :=
    (e'.continuousLinearEquivAt ℝ x hx').symm.trans
      ((φ x).trans (e.continuousLinearEquivAt ℝ (g x) hx))
  -- It carries the reading in `e'` of an orientation to the reading in `e` of its image.
  have hT (x : B') (hx' : x ∈ e'.baseSet) (hx : g x ∈ e.baseSet)
      (o : Orientation ℝ (E' x) ι) :
      e.mapOrientation ι hx (Orientation.map ι (φ x).toLinearEquiv o) =
        Orientation.map ι (T x hx' hx).toLinearEquiv (e'.mapOrientation ι hx' o) := by
    have hTl : (T x hx' hx).toLinearEquiv = (e'.linearEquivAt ℝ x hx').symm.trans
        ((φ x).toLinearEquiv.trans (e.linearEquivAt ℝ (g x) hx)) :=
      LinearEquiv.ext fun v ↦ by
        simp [T, e.coe_continuousLinearEquivAt_eq hx, e'.symm_continuousLinearEquivAt_eq hx',
          e.coe_linearMapAt_of_mem hx, e'.symmL_apply hx']
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply, hTl]
    simp only [Orientation.map_trans, ← Orientation.map_symm, Equiv.symm_apply_apply]
  have hU : e'.baseSet ∩ g ⁻¹' e.baseSet ∈ 𝓝 b' :=
    (e'.open_baseSet.inter (e.open_baseSet.preimage g.continuous)).mem_nhds ⟨hb', hb⟩
  -- Read without membership hypotheses, `T x` is continuous at `b'`.
  let L (x : B') : F' →L[ℝ] F :=
    (e.continuousLinearMapAt ℝ (g x)).comp ((φ x : E' x →L[ℝ] E (g x)).comp (e'.symmL ℝ x))
  have hL (x : B') (hx' : x ∈ e'.baseSet) (hx : g x ∈ e.baseSet) :
      (T x hx' hx : F' →L[ℝ] F) = L x := by
    ext v
    simp [L, T, e.coe_continuousLinearEquivAt_eq hx, e'.symm_continuousLinearEquivAt_eq hx']
  have hS := Orientation.eventually_map_eq_map_of_continuousAt hι (e'.mapOrientation ι hb' o')
    (f₀ := T b' hb' hb) (L := L)
    (fun _ ↦ (continuousOn_continuousLinearMapAt_comp_symmL
      (φ := fun b' ↦ (φ b' : E' b' →L[ℝ] E (g b'))) hφ e e').continuousAt hU)
    (hL b' hb' hb).symm
  filter_upwards [hS] with x hxS hx' hx o ho
  rw [hT x hx' hx, ho, hxS _ (hL x hx' hx), ← hT b' hb' hb]

/-- Near a point {lean}`b'`, the fibre orientations obtained by pulling back {lean}`o` along
{lean}`φ` are locally constant when read in the preferred trivialization of {lean}`E'` at
{lean}`b'`. -/
private theorem eventually_mapOrientation_comap (hι : Fintype.card ι = finrank ℝ F')
    (o : VectorBundleOrientation F E ι)
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (b' : B') :
    ∀ᶠ x in 𝓝 b', ∀ hx : x ∈ (trivializationAt F' E' b').baseSet,
      (trivializationAt F' E' b').mapOrientation ι hx
          (Orientation.map ι (φ x).symm.toLinearEquiv (o (g x))) =
        (trivializationAt F' E' b').mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' b')
          (Orientation.map ι (φ b').symm.toLinearEquiv (o (g b'))) := by
  set e' := trivializationAt F' E' b'
  set e := trivializationAt F E (g b')
  have hb' : b' ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' b'
  have hb : g b' ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g b')
  -- `φ x` carries the pull-back of `o (g x)` back to `o (g x)`.
  have hmap (x : B') (o₁ : Orientation ℝ (E (g x)) ι) :
      Orientation.map ι (φ x).toLinearEquiv (Orientation.map ι (φ x).symm.toLinearEquiv o₁) =
        o₁ := by
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm, Equiv.apply_symm_apply]
  filter_upwards [eventually_mapOrientation_map_eq hι hφ e e' hb' hb
      (Orientation.map ι (φ b').symm.toLinearEquiv (o (g b'))),
    (e.open_baseSet.preimage g.continuous).mem_nhds hb,
    g.continuous.continuousAt.eventually (o.eventually_mapOrientation_eq' (g b'))]
    with x hxS hxU hxo hx'
  -- The reading is that of the pull-back at `b'` or its opposite; the opposite would reverse the
  -- reading of `o` in `e`, which is locally constant.
  refine (Orientation.eq_or_eq_neg_of_card_eq_finrank _ _ hι).resolve_right fun h ↦ ?_
  have h' := hxS hx' hxU (-(Orientation.map ι (φ x).symm.toLinearEquiv (o (g x)))) (by
    rw [Trivialization.mapOrientation_neg, h]
    exact neg_neg (G := Orientation ℝ F' ι) _)
  have hneg : Orientation.map ι (φ x).toLinearEquiv
      (-(Orientation.map ι (φ x).symm.toLinearEquiv (o (g x)))) = -o (g x) :=
    (Module.Ray.map_neg _ _).trans (congrArg Neg.neg (hmap x _))
  rw [hneg, hmap, Trivialization.mapOrientation_neg] at h'
  exact Module.Ray.ne_neg_self _ (h'.symm.trans (congrArg Neg.neg (hxo hxU)))

/-- *The transport of an orientation along a fibrewise isomorphism.* For a fibrewise isomorphism
$`\varphi b' : E'_{b'} \simeq E_{g b'}` over a continuous map $`g : B' \to B`, with continuous
total-space map, the orientation of {lean}`E'` orienting the fibre over $`b'` as the pull-back of
$`o(g(b'))` along $`\varphi b'`. This needs {lean}`ι` to have cardinality the rank of {lean}`E'`. -/
def comap (hι : Fintype.card ι = finrank ℝ F') (o : VectorBundleOrientation F E ι)
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    VectorBundleOrientation F' E' ι where
  toFun b' := Orientation.map ι (φ b').symm.toLinearEquiv (o (g b'))
  eventually_mapOrientation_eq' := eventually_mapOrientation_comap hι o hφ

variable (hι : Fintype.card ι = finrank ℝ F') (o : VectorBundleOrientation F E ι)
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

theorem comap_apply (b' : B') :
    o.comap hι hφ b' = Orientation.map ι (φ b').symm.toLinearEquiv (o (g b')) :=
  (rfl)

/-- The fibrewise isomorphism {lean}`φ` carries the transported orientation to the original one. -/
@[simp]
theorem map_comap_apply (b' : B') :
    Orientation.map ι (φ b').toLinearEquiv (o.comap hι hφ b') = o (g b') := by
  rw [comap_apply, ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm,
    Equiv.apply_symm_apply]

/-- The transported orientation is the only orientation that the fibrewise isomorphism {lean}`φ`
carries to {lean}`o`. -/
theorem eq_comap_iff (o' : VectorBundleOrientation F' E' ι) :
    o' = o.comap hι hφ ↔ ∀ b', Orientation.map ι (φ b').toLinearEquiv (o' b') = o (g b') := by
  refine ⟨fun h b' ↦ h ▸ map_comap_apply hι o hφ b', fun h ↦ ext fun b' ↦ ?_⟩
  rw [comap_apply, ← h b', ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm,
    Equiv.symm_apply_apply]

@[simp]
theorem comap_neg : (-o).comap hι hφ = -o.comap hι hφ :=
  ext fun b' ↦ Module.Ray.map_neg _ (o (g b'))

/-- Transport commutes with reindexing the orientation. -/
@[simp]
theorem comap_reindex {ι' : Type*} [Fintype ι'] (f : ι ≃ ι')
    (hι' : Fintype.card ι' = finrank ℝ F') :
    (reindex f o).comap hι' hφ = reindex f (o.comap ((Fintype.card_congr f).trans hι') hφ) :=
  ext fun b' ↦ by
    rw [comap_apply, reindex_apply, reindex_apply, comap_apply, Orientation.map_reindex]

/-- Transport along a composite of fibrewise isomorphisms is the composite of the transports. -/
theorem comap_comp {B'' : Type*} [TopologicalSpace B''] {F'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] {E'' : B'' → Type*} [TopologicalSpace (TotalSpace F'' E'')]
    [∀ b, AddCommMonoid (E'' b)] [∀ b, Module ℝ (E'' b)] [∀ b, TopologicalSpace (E'' b)]
    [FiberBundle F'' E''] [VectorBundle ℝ F'' E''] {g' : C(B'', B')}
    {ψ : ∀ b'', E'' b'' ≃L[ℝ] E' (g' b'')} (hι' : Fintype.card ι = finrank ℝ F'')
    (hψ : Continuous fun v : TotalSpace F'' E'' ↦ TotalSpace.mk' F' (g' v.proj) (ψ v.proj v.snd)) :
    (o.comap hι hφ).comap hι' hψ =
      o.comap (g := g.comp g') (φ := fun b'' ↦ (ψ b'').trans (φ (g' b''))) hι' (hφ.comp hψ) :=
  ext fun b'' ↦ by
    rw [comap_apply, comap_apply, ← Orientation.map_trans]
    exact (comap_apply (g := g.comp g') (φ := fun b'' ↦ (ψ b'').trans (φ (g' b''))) hι' o
      (hφ.comp hψ) b'').symm

end VectorBundleOrientation

namespace VectorBundleOrientation

variable (hι : Fintype.card ι = finrank ℝ F) (o : VectorBundleOrientation F E ι)

/-- Transport along the identity fibre maps over the identity of the base is the identity. -/
@[simp]
theorem comap_id :
    o.comap (g := ContinuousMap.id B) (φ := fun b ↦ ContinuousLinearEquiv.refl ℝ (E b)) hι
      continuous_id = o :=
  ext fun b ↦ (comap_apply _ o _ b).trans
    (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := E b) ι) (o b))

/-- The pullback of an orientation along a continuous map {lean}`g` of bases is its transport along
the identity fibre maps $`(g^* E)_{b'} = E_{g b'}` of the pullback bundle. -/
theorem comap_refl_eq_pullback :
    o.comap (E' := (⇑g) *ᵖ E) (φ := fun b' ↦ ContinuousLinearEquiv.refl ℝ (E (g b'))) hι
      (Pullback.continuous_lift F E g) = o.pullback g :=
  -- On each fibre, transport along the identity of `(g^* E)_{b'}` fixes the orientation.
  ext fun b' ↦ (comap_apply _ o _ b').trans <|
    (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := (⇑g *ᵖ E) b') ι) (o (g b'))).trans
      (pullback_apply g o b').symm

end VectorBundleOrientation

end TauCeti
