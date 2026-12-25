/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.Pre.Presentation
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# One-edge pre-graphs of groups: amalgams, HNN extensions, and semidirect products

This file identifies the fundamental group $`\pi_1(\mathbb{A}, T)` of the one-edge pre-graphs of
groups {name (full := TauCeti.PreGraphOfGroups.segment)}`segment` and
{name (full := TauCeti.PreGraphOfGroups.loop)}`loop` with Mathlib's amalgamated products, HNN
extensions, and semidirect products:

* For arbitrary homomorphisms $`f` from $`C` to $`A` and $`g` from $`C` to $`B` and any nonempty set
  $`T` of darts of {name (full := TauCeti.SerreGraph.segment)}`SerreGraph.segment`,
  {forward (full := TauCeti.PreGraphOfGroups.π₁Tree.equivPushoutI)}`π₁Tree.equivPushoutI` identifies
  $`\pi_1(\operatorname{segment}(f, g), T)` with {name}`Monoid.PushoutI` applied to
  {forward (full := TauCeti.PreGraphOfGroups.segmentMaps)}`segmentMaps` of $`f` and $`g`, with no
  injectivity hypothesis on $`f` or $`g`. When $`f` and $`g` are injective, this agrees with
  {name}`TauCeti.GraphOfGroups.π₁Tree.equivPushoutI` via
  {forward_lean (ns := TauCeti.PreGraphOfGroups.π₁Tree)}`equivOfGraphOfGroups`.
* For injective homomorphisms $`f, g` from $`C` to $`G`,
  {forward (full := TauCeti.PreGraphOfGroups.π₁Tree.equivHNNExtension)}`π₁Tree.equivHNNExtension`
  transports {name}`TauCeti.GraphOfGroups.π₁Tree.equivHNNExtension` along
  {forward_lean (ns := TauCeti.PreGraphOfGroups.π₁Tree)}`equivOfGraphOfGroups` to
  $`\pi_1(\operatorname{loop}(f, g), \emptyset)`.
* For an automorphism $`\psi` of $`G`,
  {forward (full := TauCeti.PreGraphOfGroups.π₁Tree.equivSemidirectProduct)}`π₁Tree.equivSemidirectProduct`
  identifies $`\pi_1(\operatorname{loop}(\operatorname{id}_G, \psi), \emptyset)` with the semidirect
  product
  $`G \rtimes_{\operatorname{zpowersHom}(\operatorname{MulAut}(G), \psi)} \operatorname{Multiplicative}(\mathbb{Z})`,
  sending $`of \emptyset () g` to {name (full := SemidirectProduct.inl)}`inl` $`g` and the dart
  {lean}`((), true)` to
  {name (full := SemidirectProduct.inr)}`inr` {lean}`Multiplicative.ofAdd (-1 : ℤ)`.

## Main definitions

* {forward}`TauCeti.PreGraphOfGroups.segmentMaps`: the edge homomorphisms $`f` from $`C` to $`A` and
  $`g` from $`C` to $`B` as the family amalgamated by {name}`Monoid.PushoutI`.
* {forward}`TauCeti.PreGraphOfGroups.π₁Tree.equivPushoutI`:
  $`\pi_1(\operatorname{segment}(f, g), T) \simeq_{*} A *_C B` for arbitrary $`f, g` and nonempty
  $`T`.
* {forward}`TauCeti.PreGraphOfGroups.π₁Tree.equivHNNExtension`:
  $`\pi_1(\operatorname{loop}(f, g), \emptyset) \simeq_{*}` an {name}`HNNExtension` for injective
  $`f, g`.
* {forward}`TauCeti.PreGraphOfGroups.π₁Tree.equivSemidirectProduct`:
  $`\pi_1(\operatorname{loop}(\operatorname{id}, \psi), \emptyset) \simeq_{*} G \rtimes_{\operatorname{zpowersHom}(\operatorname{MulAut}(G), \psi)} \operatorname{Multiplicative}(\mathbb{Z})`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Examples 1B.12 and 1B.13.
-/

public section

universe w x

namespace TauCeti.PreGraphOfGroups

/-! ### The segment: amalgamated products without injectivity -/

section segment

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C] (f : C →* A) (g : C →* B)

/-- The homomorphisms {lean}`f : C →* A` and {lean}`g : C →* B` of the segment, as the
vertex-indexed family amalgamated by {name}`Monoid.PushoutI`. -/
def segmentMaps : ∀ b : SerreGraph.segment.V, C →* (segment f g).vertexGroup b
  | false => f
  | true => g

@[simp] theorem segmentMaps_false : segmentMaps f g false = f := (rfl)

@[simp] theorem segmentMaps_true : segmentMaps f g true = g := (rfl)

/-- The group structures of the vertex groups of {lean}`segment f g` at Boolean indices. -/
instance (b : Bool) : Group ((segment f g).vertexGroup b) :=
  (segment f g).instGroupVertexGroup b

/-- The {name}`segmentMaps` family of {name}`GraphOfGroups.segment` equals that of
{name}`PreGraphOfGroups.segment`. -/
theorem segmentMaps_eq_graphOfGroups (hf : Function.Injective f) (hg : Function.Injective g) :
    GraphOfGroups.segmentMaps f g hf hg = segmentMaps f g := by
  funext b
  cases b
  · rw [GraphOfGroups.segmentMaps_false, segmentMaps_false]
  · rw [GraphOfGroups.segmentMaps_true, segmentMaps_true]

namespace π₁Tree

variable {f g} {T : Set SerreGraph.segment.E}

private theorem edge_false_mul_of_true (c : C) :
    edge T false * of (𝔸 := segment f g) T true (g c) =
      of (𝔸 := segment f g) T false (f c) * edge T false := by
  have h := edge_mul_of_ω (𝔸 := segment f g) (T := T) false c
  rwa [segment_ω_false, segment_α_false] at h

/-- In $`\pi_1(\operatorname{segment}(f, g), T)` with {lean}`T` nonempty, both darts are trivial. -/
@[simp] theorem edge_segment_eq_one (hT : T.Nonempty) (e : SerreGraph.segment.E) :
    (edge T e : π₁Tree (segment f g) T) = 1 := by
  obtain ⟨e', he'⟩ := hT
  obtain rfl | rfl : e = e' ∨ e = SerreGraph.segment.rev e' := by
    cases e <;> cases e' <;> first | exact .inl rfl | exact .inr rfl
  · exact edge_eq_one he'
  · rw [edge_rev, edge_eq_one he', inv_one]

/-- In $`\pi_1(\operatorname{segment}(f, g), T)` with {lean}`T` nonempty, the two images of the edge
group agree. -/
@[simp] theorem of_true_eq_of_false (hT : T.Nonempty) (c : C) :
    of (𝔸 := segment f g) T true (g c) = of (𝔸 := segment f g) T false (f c) := by
  have h := edge_false_mul_of_true (f := f) (g := g) (T := T) c
  rwa [edge_segment_eq_one hT false, one_mul, mul_one] at h

variable (f g) in
/-- The fundamental group of the segment pre-graph of groups, relative to a nonempty set {lean}`T`
of darts, is the amalgamated product {lean}`Monoid.PushoutI (segmentMaps f g)` of its vertex groups
over the edge group, with no injectivity hypothesis on {lean}`f` or {lean}`g`. The vertex groups map
by the identity and both darts map to $`1`. -/
noncomputable def equivPushoutI (hT : T.Nonempty) :
    π₁Tree (segment f g) T ≃* Monoid.PushoutI (segmentMaps f g) :=
  MonoidHom.toMulEquiv
    (lift (fun b => Monoid.PushoutI.of b) (fun _ => 1) (fun _ _ => rfl) (fun _ => by simp)
      (fun e c => by
        simp only [one_mul, inv_one, mul_one]
        cases e
        · simp only [segment_ω_false, segment_α_false]
          exact (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g) true c).trans
            (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g) false c).symm
        · simp only [segment_ω_true, segment_α_true]
          exact (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g) false c).trans
            (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g) true c).symm))
    (Monoid.PushoutI.lift (fun b => of T b)
      (MonoidHom.comp (N := A) (of (𝔸 := segment f g) T false) f) fun b => by
      cases b
      · rw [segmentMaps_false]
        -- `(segment f g).vertexGroup false` reduces definitionally to `A`.
        rfl
      · rw [segmentMaps_true]
        exact MonoidHom.ext (of_true_eq_of_false hT))
    (hom_ext (fun b => by ext; simp) fun e => by simp [hT])
    (by
      have : Nonempty SerreGraph.segment.V := ⟨false⟩
      exact Monoid.PushoutI.hom_ext_nonempty fun b => by ext; simp)

@[simp] theorem equivPushoutI_of (hT : T.Nonempty) (b : SerreGraph.segment.V)
    (a : (segment f g).vertexGroup b) :
    equivPushoutI f g hT (of T b a) = Monoid.PushoutI.of b a :=
  lift_of ..

theorem equivPushoutI_edge (hT : T.Nonempty) (e : SerreGraph.segment.E) :
    equivPushoutI f g hT (edge T e) = 1 :=
  lift_edge ..

@[simp] theorem equivPushoutI_symm_of (hT : T.Nonempty) (b : SerreGraph.segment.V)
    (a : (segment f g).vertexGroup b) :
    (equivPushoutI f g hT).symm (Monoid.PushoutI.of b a) = of T b a :=
  (MulEquiv.symm_apply_eq _).2 (equivPushoutI_of hT b a).symm

private theorem cast_pushoutI_of_segmentMaps (hf : Function.Injective f)
    (hg : Function.Injective g) (b : SerreGraph.segment.V) (a : (segment f g).vertexGroup b) :
    MulEquiv.cast (M := Monoid.PushoutI) (segmentMaps_eq_graphOfGroups f g hf hg)
        (Monoid.PushoutI.of b a) =
      Monoid.PushoutI.of (φ := segmentMaps f g) b a := by
  generalize segmentMaps_eq_graphOfGroups f g hf hg = h
  revert h
  generalize GraphOfGroups.segmentMaps f g hf hg = φ
  rintro rfl
  rfl

/-- For injective {lean}`f` and {lean}`g`, {name}`equivPushoutI` agrees with
{name}`TauCeti.GraphOfGroups.π₁Tree.equivPushoutI` through {name}`equivOfGraphOfGroups`. -/
theorem equivPushoutI_equivOfGraphOfGroups (hf : Function.Injective f)
    (hg : Function.Injective g) (hT : T.Nonempty)
    (x : (GraphOfGroups.segment f g hf hg).π₁Tree T) :
    equivPushoutI f g hT (equivOfGraphOfGroups (GraphOfGroups.segment f g hf hg) T x) =
      MulEquiv.cast (M := Monoid.PushoutI) (segmentMaps_eq_graphOfGroups f g hf hg)
        (GraphOfGroups.π₁Tree.equivPushoutI f g hf hg hT x) := by
  let eCast : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →*
      Monoid.PushoutI (segmentMaps f g) :=
    (MulEquiv.cast (M := Monoid.PushoutI) (segmentMaps_eq_graphOfGroups f g hf hg)).toMonoidHom
  -- `ofGraphOfGroups (GraphOfGroups.segment f g hf hg)` agrees definitionally with `segment f g`
  -- (`ofGraphOfGroups_segment`) at default transparency, so the composite homomorphism is
  -- well-typed; `simp`/`rw` cannot match `MonoidHom.comp_apply` across this mismatch, so each
  -- branch below begins with a `rfl` step in `calc` to unfold the composition.
  have hF :
      (equivPushoutI f g hT).toMonoidHom.comp
          (equivOfGraphOfGroups (GraphOfGroups.segment f g hf hg) T).toMonoidHom =
        eCast.comp (GraphOfGroups.π₁Tree.equivPushoutI f g hf hg hT).toMonoidHom := by
    refine GraphOfGroups.π₁Tree.hom_ext (fun b => MonoidHom.ext fun a => ?_) fun e => ?_
    · calc
        _ = equivPushoutI f g hT
              (equivOfGraphOfGroups (GraphOfGroups.segment f g hf hg) T
                (GraphOfGroups.π₁Tree.of T b a)) := rfl
        _ = Monoid.PushoutI.of (φ := segmentMaps f g) b a := by
          rw [equivOfGraphOfGroups_of]
          exact equivPushoutI_of hT b a
        _ = _ := by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eCast,
            GraphOfGroups.π₁Tree.equivPushoutI_of]
          exact (cast_pushoutI_of_segmentMaps hf hg b a).symm
    · calc
        _ = equivPushoutI f g hT
              (equivOfGraphOfGroups (GraphOfGroups.segment f g hf hg) T
                (GraphOfGroups.π₁Tree.edge T e)) := rfl
        _ = 1 := by
          rw [equivOfGraphOfGroups_edge]
          exact equivPushoutI_edge hT e
        _ = _ := by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            GraphOfGroups.π₁Tree.equivPushoutI_edge, map_one]
  exact DFunLike.congr_fun hF x

end π₁Tree

end segment

/-! ### The loop: HNN extensions and semidirect products -/

section loop

variable {G : Type w} {C : Type x} [Group G] [Group C]

namespace π₁Tree

/-- For injective homomorphisms $`f, g` from $`C` to $`G`,
$`\pi_1(\operatorname{loop}(f, g), \emptyset)` is isomorphic to the HNN extension
{lean}`HNNExtension G f.range g.range (f.rangeEquivRange g _)`, obtained by transporting
{name}`TauCeti.GraphOfGroups.π₁Tree.equivHNNExtension` along {name}`equivOfGraphOfGroups`. -/
noncomputable def equivHNNExtension (f g : C →* G) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    π₁Tree (loop f g) ∅ ≃*
      HNNExtension G f.range g.range
        (f.rangeEquivRange g (MonoidHom.ker_eq_ker_of_injective hf hg)) :=
  (equivOfGraphOfGroups (GraphOfGroups.loop f g hf hg) ∅).symm.trans
    (GraphOfGroups.π₁Tree.equivHNNExtension f g hf hg)

@[simp] theorem equivHNNExtension_of (f g : C →* G) (hf : Function.Injective f)
    (hg : Function.Injective g) (a : G) :
    equivHNNExtension f g hf hg (of ∅ () a) = HNNExtension.of a :=
  (congrArg (GraphOfGroups.π₁Tree.equivHNNExtension f g hf hg)
      (equivOfGraphOfGroups_symm_of (GraphOfGroups.loop f g hf hg) ∅ () a)).trans
    (GraphOfGroups.π₁Tree.equivHNNExtension_of f g hf hg a)

@[simp] theorem equivHNNExtension_edge_true (f g : C →* G) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    equivHNNExtension f g hf hg (edge ∅ ((), true)) = HNNExtension.t⁻¹ :=
  (congrArg (GraphOfGroups.π₁Tree.equivHNNExtension f g hf hg)
      (equivOfGraphOfGroups_symm_edge (GraphOfGroups.loop f g hf hg) ∅ ((), true))).trans
    (GraphOfGroups.π₁Tree.equivHNNExtension_edge_true f g hf hg)

@[simp] theorem equivHNNExtension_edge_false (f g : C →* G) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    equivHNNExtension f g hf hg (edge ∅ ((), false)) = HNNExtension.t :=
  (congrArg (GraphOfGroups.π₁Tree.equivHNNExtension f g hf hg)
      (equivOfGraphOfGroups_symm_edge (GraphOfGroups.loop f g hf hg) ∅ ((), false))).trans
    (GraphOfGroups.π₁Tree.equivHNNExtension_edge_false f g hf hg)

@[simp] theorem equivHNNExtension_symm_of (f g : C →* G) (hf : Function.Injective f)
    (hg : Function.Injective g) (a : G) :
    (equivHNNExtension f g hf hg).symm (HNNExtension.of a) = of ∅ () a :=
  (MulEquiv.symm_apply_eq _).2 (equivHNNExtension_of f g hf hg a).symm

@[simp] theorem equivHNNExtension_symm_t (f g : C →* G) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    (equivHNNExtension f g hf hg).symm HNNExtension.t = edge ∅ ((), false) :=
  (MulEquiv.symm_apply_eq _).2 (equivHNNExtension_edge_false f g hf hg).symm

end π₁Tree

end loop

section SemidirectProduct

variable {G : Type w} [Group G] (ψ : MulAut G)

namespace π₁Tree

private theorem edge_false_mul_of_semidirect (c : G) :
    edge ∅ ((), false) * of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () c *
        (edge ∅ ((), false))⁻¹ =
      of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () (ψ c) := by
  have h := edge_mul_of_ω_mul_edge_inv (𝔸 := loop (MonoidHom.id G) (ψ : G →* G))
    (T := ∅) ((), false) c
  rw [loop_ω_false, loop_α_false] at h
  exact h

private theorem edge_true_mul_of_semidirect (c : G) :
    (edge ∅ ((), false))⁻¹ * of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () (ψ c) *
        edge ∅ ((), false) =
      of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () c := by
  have h := edge_mul_of_ω_mul_edge_inv (𝔸 := loop (MonoidHom.id G) (ψ : G →* G))
    (T := ∅) ((), true) c
  rw [loop_ω_true, loop_α_true] at h
  have hrev : edge (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ ((), true) =
      (edge ∅ ((), false))⁻¹ :=
    edge_rev (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) (T := ∅) ((), false)
  rw [hrev, inv_inv] at h
  exact h

private theorem zpow_edge_false_conj_of (n : ℤ) (c : G) :
    of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () ((ψ ^ n) c) =
      edge ∅ ((), false) ^ n * of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () c *
        (edge ∅ ((), false) ^ n)⁻¹ := by
  induction n using Int.induction_on generalizing c with
  | zero => simp only [zpow_zero, one_mul, inv_one, mul_one, MulAut.one_apply]
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih (ψ c), ← edge_false_mul_of_semidirect,
      zpow_add_one, mul_inv_rev]
    group
  | pred k ih =>
    have hinv (x : G) :
        (edge (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ ((), false))⁻¹ *
            of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () x * edge ∅ ((), false) =
          of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ () (ψ.symm x) := by
      have h := edge_true_mul_of_semidirect ψ (ψ.symm x)
      rwa [ψ.apply_symm_apply] at h
    rw [zpow_sub_one, MulAut.mul_apply, MulAut.inv_def, ih (ψ.symm c), ← hinv c,
      zpow_sub_one, mul_inv_rev, inv_inv]
    group

private def toSemidirect :
    π₁Tree (loop (MonoidHom.id G) (ψ : G →* G)) ∅ →*
      G ⋊[zpowersHom (MulAut G) ψ] Multiplicative ℤ :=
  lift (fun _ => SemidirectProduct.inl)
    (fun e => SemidirectProduct.inr (Multiplicative.ofAdd (cond e.2 (-1 : ℤ) 1)))
    (fun _ h => h.elim)
    (fun e => by
      obtain ⟨⟨⟩, _ | _⟩ := e
      · simp [← map_inv, ← ofAdd_neg]
      · simp [← map_inv, ← ofAdd_neg])
    (fun e (c : G) => by
      obtain ⟨⟨⟩, _ | _⟩ := e
      · rw [loop_ω_false, loop_α_false]
        have h := SemidirectProduct.inl_aut (φ := zpowersHom (MulAut G) ψ)
          (Multiplicative.ofAdd 1) c
        simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one, map_inv] at h
        exact h.symm
      · rw [loop_ω_true, loop_α_true]
        have h := SemidirectProduct.inl_aut (φ := zpowersHom (MulAut G) ψ)
          (Multiplicative.ofAdd (-1)) (ψ c)
        simp only [zpowersHom_apply, toAdd_ofAdd, zpow_neg_one, MulAut.inv_def,
          MulEquiv.symm_apply_apply, map_inv] at h
        exact h.symm)

private def ofSemidirect :
    G ⋊[zpowersHom (MulAut G) ψ] Multiplicative ℤ →*
      π₁Tree (loop (MonoidHom.id G) (ψ : G →* G)) ∅ :=
  SemidirectProduct.lift
    (of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ ())
    (zpowersHom _ (edge ∅ ((), false)))
    fun g => MonoidHom.ext fun c => by
      simp only [zpowersHom_apply]
      exact zpow_edge_false_conj_of ψ g.toAdd c

private theorem toSemidirect_of (g : G) :
    toSemidirect ψ (of ∅ () g) = SemidirectProduct.inl g :=
  lift_of (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) (T := ∅) _ _ _ _ _ () g

private theorem toSemidirect_edge_true :
    toSemidirect ψ (edge ∅ ((), true)) = SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :=
  lift_edge (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) (T := ∅) _ _ _ _ _ ((), true)

private theorem toSemidirect_edge_false :
    toSemidirect ψ (edge ∅ ((), false)) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  lift_edge (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) (T := ∅) _ _ _ _ _ ((), false)

private theorem ofSemidirect_inl (g : G) :
    ofSemidirect ψ (SemidirectProduct.inl g) = of ∅ () g :=
  SemidirectProduct.lift_inl ..

private theorem ofSemidirect_inr (n : Multiplicative ℤ) :
    ofSemidirect ψ (SemidirectProduct.inr n) = edge ∅ ((), false) ^ n.toAdd :=
  (SemidirectProduct.lift_inr ..).trans
    (zpowersHom_apply _ (edge (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) ∅ ((), false)) n)

/-- For an automorphism {lean}`ψ` of {lean}`G`, the fundamental group of the loop with
$`\alpha = id` and $`\omega = \psi` is isomorphic to the semidirect product
{lean}`G ⋊[zpowersHom (MulAut G) ψ] Multiplicative ℤ`, sending $`of \emptyset () g` to
{name (full := SemidirectProduct.inl)}`inl` $`g` and the dart {lean}`((), true)` to
{name (full := SemidirectProduct.inr)}`inr` {lean}`Multiplicative.ofAdd (-1 : ℤ)`. -/
def equivSemidirectProduct :
    π₁Tree (loop (MonoidHom.id G) (ψ : G →* G)) ∅ ≃*
      G ⋊[zpowersHom (MulAut G) ψ] Multiplicative ℤ :=
  MonoidHom.toMulEquiv (toSemidirect ψ) (ofSemidirect ψ)
    (hom_ext
      (fun _ => MonoidHom.ext fun g =>
        (congrArg (ofSemidirect ψ) (toSemidirect_of ψ g)).trans (ofSemidirect_inl ψ g))
      fun e => by
        obtain ⟨⟨⟩, _ | _⟩ := e
        · simp [toSemidirect_edge_false, ofSemidirect_inr]
        · simpa [toSemidirect_edge_true, ofSemidirect_inr] using
            (edge_rev (𝔸 := loop (MonoidHom.id G) (ψ : G →* G)) (T := ∅) ((), false)).symm)
    (SemidirectProduct.hom_ext
      (MonoidHom.ext fun g =>
        (congrArg (toSemidirect ψ) (ofSemidirect_inl ψ g)).trans (toSemidirect_of ψ g))
      (MonoidHom.ext_mint (by simp [ofSemidirect_inr, toSemidirect_edge_false])))

@[simp] theorem equivSemidirectProduct_of (g : G) :
    equivSemidirectProduct ψ (of ∅ () g) = SemidirectProduct.inl g :=
  toSemidirect_of ψ g

@[simp] theorem equivSemidirectProduct_edge_true :
    equivSemidirectProduct ψ (edge ∅ ((), true)) =
      SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :=
  toSemidirect_edge_true ψ

@[simp] theorem equivSemidirectProduct_edge_false :
    equivSemidirectProduct ψ (edge ∅ ((), false)) =
      SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  toSemidirect_edge_false ψ

@[simp] theorem equivSemidirectProduct_symm_inl (g : G) :
    (equivSemidirectProduct ψ).symm (SemidirectProduct.inl g) = of ∅ () g :=
  ofSemidirect_inl ψ g

@[simp] theorem equivSemidirectProduct_symm_inr (n : Multiplicative ℤ) :
    (equivSemidirectProduct ψ).symm (SemidirectProduct.inr n) =
      edge ∅ ((), false) ^ n.toAdd :=
  ofSemidirect_inr ψ n

end π₁Tree

end SemidirectProduct

end TauCeti.PreGraphOfGroups
