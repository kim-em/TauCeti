/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PushoutI
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Invariants

import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Low-degree cohomology of an amalgamated product

Let $`G = \operatorname{PushoutI}(\varphi)` be the amalgamated product of a family of groups $`G_i`
along homomorphisms $`\varphi_i \colon H \to G_i` from a common base $`H` (Mathlib's
{name}`Monoid.PushoutI`; no injectivity is assumed), and let $`A` be a $`k`-linear representation of
$`G`. This file computes $`H^0(G, A)` and $`H^1(G, A)` from the factors and the base.

A one-cocycle on $`G` is the same as a family of one-cocycles on the factors and a one-cocycle on
the base which agree on $`H`: such a family glues ({forward}`TauCeti.groupCohomology.pushoutILift`),
and a one-cocycle on $`G` is determined by its restrictions
({forward}`TauCeti.groupCohomology.cocycles₁_ext_pushoutI`). The glued cocycle is the translation
part of the affine action of $`G` on $`A` obtained from the universal property
{name}`Monoid.PushoutI.lift`, the affine actions $`v \mapsto g \cdot v + f g` of the factors and of
the base ({name}`groupCohomology.cocycles₁.affinePerm`) being compatible on $`H`.

From the gluing we obtain the low-degree Mayer–Vietoris sequence of the amalgam,
$$`0 → A^G → A^H × ∏_i A^{G_i} → ∏_i A^H → H¹(G, A) → H¹(H, A) × ∏_i H¹(G_i, A),`
where the first map is the inclusion of invariants ({forward}`Representation.pushoutIRes₀`), the
second sends $`(w, a)` to $`(a i - w)_i` ({forward}`Representation.pushoutIDiff₀`), the connecting
map sends $`u` to the class of the cocycle that is $`g \mapsto g \cdot u i - u i` on $`G_i` and
vanishes on $`H` ({forward}`TauCeti.groupCohomology.pushoutIδ`), and the last map is restriction
({forward}`TauCeti.groupCohomology.pushoutIRes₁`). It is exact at every displayed term
({forward}`Representation.pushoutIRes₀_injective`,
{forward}`Representation.exact_pushoutIRes₀_pushoutIDiff₀`,
{forward}`TauCeti.groupCohomology.exact_pushoutIDiff₀_pushoutIδ`,
{forward}`TauCeti.groupCohomology.exact_pushoutIδ_pushoutIRes₁`). This is the Mayer–Vietoris
sequence of the tree of groups with a central vertex $`H` joined to a vertex $`G_i` for each $`i`,
all edge groups being $`H`. For an amalgam $`G_1 *_H G_2` of two groups, discarding the redundant
vertex $`H` gives the classical sequence
$`0 \to A^G \to A^{G_1} \times A^{G_2} \to A^H \to H^1(G, A) \to H^1(G_1, A) \times H^1(G_2, A)`,
with middle map $`(a, b) \mapsto a - b`; its connecting map is
$`u \mapsto \operatorname{pushoutI\delta}(u, 0)`.

When there is at least one factor and $`H^1` of every factor vanishes, for instance for finite
groups whose orders are invertible in $`k`
({name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction")}`groupCohomology.subsingleton_of_isUnit_natCard`),
the restriction to the base, which factors through any $`G_i`, vanishes too, and the sequence
computes $`H^1(G, A)` as the cokernel of
{forward (full := Representation.pushoutIDiff₀)}`pushoutIDiff₀`. Over a field, with finitely many
factors and $`A` finite-dimensional, this gives
$`\dim H^1(G, A) + \dim A^H + \sum_i \dim A^{G_i} = |\iota| \dim A^H + \dim A^G`
({forward}`TauCeti.groupCohomology.finrank_H1_pushoutI_add`). Transported along
$`\operatorname{SL}(2, \mathbb{Z}) \cong \mathbb{Z}/4 *_{\mathbb{Z}/2} \mathbb{Z}/6`
({name (scope := "TauCeti.NumberTheory.Modular.Amalgam")}`TauCeti.ModularGroup.slAmalgamEquiv`), for
a complex representation $`W` on which $`-1` acts trivially, so that $`W^H = W`, this is the formula
$`\dim H^1(\operatorname{SL}(2, \mathbb{Z}), W) = \dim W - \dim W^{\mathbb{Z}/4} - \dim W^{\mathbb{Z}/6} + \dim W^{\operatorname{SL}(2, \mathbb{Z})}`
({name (scope := "TauCeti.NumberTheory.Modular.GroupCohomology")}`TauCeti.ModularGroup.finrank_H1_add_of_ρ_neg_one_eq_one`).

## References

* J.-P. Serre, _Trees_, Springer, 1980, Chapter II, §2.8 (the cohomology exact sequence of an
  amalgam).
* Formally: the affine action used to glue cocycles is the device by which
  {name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup")}`Representation.presentedCocyclesEquiv`,
  of {module -checked}`TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup`,
  builds cocycles on a presented group.
-/

public noncomputable section

open CategoryTheory groupCohomology Monoid Rep

universe u w

/-! ### Invariants of an amalgamated product -/

namespace Representation

variable {k : Type*} [CommRing k]

variable {ι H V : Type*} {G : ι → Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}
  [AddCommGroup V] [Module k V] (ρ : Representation k (PushoutI φ) V)

/-- A vector is invariant under {lean}`PushoutI φ` exactly when it is invariant under the base and
under every factor. -/
theorem mem_invariants_pushoutI_iff {v : V} :
    v ∈ ρ.invariants ↔ v ∈ invariants (ρ.comp (PushoutI.base φ)) ∧
      ∀ i, v ∈ invariants (ρ.comp (PushoutI.of (φ := φ) i)) := by
  refine ⟨fun hv ↦ ⟨fun h ↦ hv _, fun i g ↦ hv _⟩, fun ⟨hbase, hof⟩ x ↦ ?_⟩
  induction x using PushoutI.induction_on with
  | of i g => exact hof i g
  | base h => exact hbase h
  | mul x y hx hy => rw [map_mul, mul_apply_eq_comp, hy, hx]

/-- A vector invariant under a factor {lean}`G i` is invariant under the base {lean}`H`. -/
theorem invariants_comp_of_le_invariants_comp_base (i : ι) :
    invariants (ρ.comp (PushoutI.of (φ := φ) i)) ≤ invariants (ρ.comp (PushoutI.base φ)) :=
  fun v hv h ↦ by simpa [← PushoutI.of_apply_eq_base φ i h] using hv (φ i h)

/-- The restriction of invariants $`V^G \to V^H \times \prod_i V^{G_i}` of the Mayer–Vietoris
sequence of the amalgamated product $`G = \operatorname{PushoutI}(\varphi)`. -/
def pushoutIRes₀ : ρ.invariants →ₗ[k] invariants (ρ.comp (PushoutI.base φ)) ×
    ∀ i, invariants (ρ.comp (PushoutI.of (φ := φ) i)) :=
  (Submodule.inclusion fun _ ↦ ((mem_invariants_pushoutI_iff ρ).1 · |>.1)).prod
    (LinearMap.pi fun i ↦ Submodule.inclusion fun _ ↦ ((mem_invariants_pushoutI_iff ρ).1 · |>.2 i))

/-- The difference map $`(w, a) \mapsto (a i - w)_i`, $`V^H \times \prod_i V^{G_i} \to \prod_i V^H`,
of the Mayer–Vietoris sequence of {lean}`PushoutI φ`. -/
def pushoutIDiff₀ : invariants (ρ.comp (PushoutI.base φ)) ×
    (∀ i, invariants (ρ.comp (PushoutI.of (φ := φ) i))) →ₗ[k]
      ι → invariants (ρ.comp (PushoutI.base φ)) :=
  LinearMap.pi fun i ↦ Submodule.inclusion (invariants_comp_of_le_invariants_comp_base ρ i) ∘ₗ
    LinearMap.proj i ∘ₗ LinearMap.snd _ _ _ - LinearMap.fst _ _ _

variable {ρ}

@[simp]
theorem coe_pushoutIRes₀_fst (w : ρ.invariants) : ((pushoutIRes₀ ρ w).1 : V) = w :=
  (rfl)

@[simp]
theorem coe_pushoutIRes₀_snd (w : ρ.invariants) (i : ι) : ((pushoutIRes₀ ρ w).2 i : V) = w :=
  (rfl)

@[simp]
theorem coe_pushoutIDiff₀_apply (p : invariants (ρ.comp (PushoutI.base φ)) ×
    ∀ i, invariants (ρ.comp (PushoutI.of (φ := φ) i))) (i : ι) :
    (pushoutIDiff₀ ρ p i : V) = p.2 i - p.1 :=
  (rfl)

variable (ρ)

theorem pushoutIRes₀_injective : Function.Injective (pushoutIRes₀ ρ) := fun w w' h ↦
  Subtype.ext <| by simpa using congrArg (fun p ↦ (p.1 : V)) h

/-- *Exactness at $`V^H \times \prod_i V^{G_i}`.* A pair $`(w, a)` has vanishing differences
$`a(i) - w` exactly when it is the restriction of a {lean}`PushoutI φ`-invariant vector. -/
theorem exact_pushoutIRes₀_pushoutIDiff₀ : Function.Exact (pushoutIRes₀ ρ) (pushoutIDiff₀ ρ) := by
  intro p
  constructor
  · intro hp
    obtain ⟨w, a⟩ := p
    have ha (i : ι) : (a i : V) = w := by
      simpa [sub_eq_zero] using congrArg Subtype.val (congrFun hp i)
    refine ⟨⟨w, (mem_invariants_pushoutI_iff ρ).2
      ⟨w.property, fun i ↦ ha i ▸ (a i).property⟩⟩, ?_⟩
    ext i <;> simp [ha]
  · rintro ⟨v, rfl⟩
    ext i
    simp

end Representation

namespace TauCeti.groupCohomology

variable {k ι H : Type u} {G : ι → Type u} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

section Cocycles

variable [CommRing k] {A : Rep.{w} k (PushoutI φ)}

/-! ### Gluing one-cocycles -/

/-- The affine action of {lean}`PushoutI φ` on {lean}`A` glued from the affine actions
({name}`groupCohomology.cocycles₁.affinePerm`) of compatible one-cocycles on the factors and on the
base. -/
private def pushoutIPerm (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) :
    PushoutI φ →* Equiv.Perm A :=
  PushoutI.lift (fun i ↦ cocycles₁.affinePerm (f i)) (cocycles₁.affinePerm c)
    fun i ↦ MonoidHom.ext fun h ↦ Equiv.ext fun v ↦ by simp [hf, PushoutI.of_apply_eq_base]

private theorem pushoutIPerm_of (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (i : ι)
    (g : G i) (v : A) : pushoutIPerm f c hf (PushoutI.of i g : PushoutI φ) v =
      A.ρ (PushoutI.of i g : PushoutI φ) v + f i g := by
  simp [pushoutIPerm]

private theorem pushoutIPerm_base (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (h : H)
    (v : A) : pushoutIPerm f c hf (PushoutI.base φ h) v = A.ρ (PushoutI.base φ h) v + c h := by
  simp [pushoutIPerm]

private theorem pushoutIPerm_apply (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h)
    (x : PushoutI φ) (v : A) :
    pushoutIPerm f c hf x v = A.ρ x v + pushoutIPerm f c hf x 0 := by
  induction x using PushoutI.induction_on generalizing v with
  | of i g => rw [pushoutIPerm_of, pushoutIPerm_of, map_zero, zero_add]
  | base h => rw [pushoutIPerm_base, pushoutIPerm_base, map_zero, zero_add]
  | mul x y hx hy =>
    -- Apply the induction hypotheses, then expand `ρ (x * y)` and reassociate.
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx, hx (pushoutIPerm f c hf y 0)]
    simp [add_assoc]

/-- *Gluing one-cocycles on an amalgamated product.* One-cocycles $`f(i)` on the factors $`G_i` and
{lean}`c` on the base {lean}`H` of {lean}`PushoutI φ` which agree on {lean}`H`,
{lean}`∀ i h, f i (φ i h) = c h`, are the restrictions of a one-cocycle on {lean}`PushoutI φ`
({forward}`TauCeti.groupCohomology.pushoutILift_of`,
{forward}`TauCeti.groupCohomology.pushoutILift_base`), which is unique by
{forward}`TauCeti.groupCohomology.cocycles₁_ext_pushoutI`. -/
def pushoutILift (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) : cocycles₁ A :=
  ⟨fun x ↦ pushoutIPerm f c hf x 0, (mem_cocycles₁_iff _).2 fun x y ↦ by
    rw [map_mul, Equiv.Perm.mul_apply, pushoutIPerm_apply]⟩

@[simp]
theorem pushoutILift_of (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (i : ι)
    (g : G i) : pushoutILift f c hf (PushoutI.of i g) = f i g := by
  rw [pushoutILift, cocycles₁.coe_mk, pushoutIPerm_of, map_zero, zero_add]

@[simp]
theorem pushoutILift_base (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (h : H) :
    pushoutILift f c hf (PushoutI.base φ h) = c h := by
  rw [pushoutILift, cocycles₁.coe_mk, pushoutIPerm_base, map_zero, zero_add]

/-- A one-cocycle on {lean}`PushoutI φ` is determined by its values on the factors and on the base.
-/
theorem cocycles₁_ext_pushoutI {F F' : cocycles₁ A}
    (hof : ∀ i (g : G i), F (PushoutI.of i g) = F' (PushoutI.of i g))
    (hbase : ∀ h, F (PushoutI.base φ h) = F' (PushoutI.base φ h)) : F = F' := by
  refine cocycles₁_ext fun x ↦ ?_
  induction x using PushoutI.induction_on with
  | of i g => exact hof i g
  | base h => exact hbase h
  | mul x y hx hy => rw [cocycles₁_map_mul, cocycles₁_map_mul F', hx, hy]

/-- With at least one factor, a one-cocycle on {lean}`PushoutI φ` is determined by its values on the
factors. -/
theorem cocycles₁_ext_pushoutI_nonempty [Nonempty ι] {F F' : cocycles₁ A}
    (hof : ∀ i (g : G i), F (PushoutI.of i g) = F' (PushoutI.of i g)) : F = F' :=
  cocycles₁_ext_pushoutI hof fun h ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← PushoutI.of_apply_eq_base φ i h]
    exact hof i _

end Cocycles

/-! ### The low-degree Mayer–Vietoris sequence -/

section Cohomology

variable [CommRing k] {A : Rep.{u} k (PushoutI φ)}

variable (A)

/-- The one-cocycle on {lean}`PushoutI φ` attached to a family $`u` of {lean}`H`-invariant vectors:
on the factor $`G_i` it is the coboundary $`g \mapsto g \cdot u i - u i`, and it vanishes on the
base. -/
def pushoutIδCocycle :
    (ι → Representation.invariants (A.ρ.comp (PushoutI.base φ))) →ₗ[k] cocycles₁ A where
  toFun u := pushoutILift (fun i ↦ d₀₁ToCocycles₁ (res (PushoutI.of (φ := φ) i) A) (u i)) 0
    fun i h ↦ by
      simpa [← PushoutI.of_apply_eq_base φ i h, sub_eq_zero] using (u i).property h
  -- `simp` does not find the coercion lemmas of `cocycles₁` through the restriction `res` on its
  -- own, so they are instantiated at `res`.
  map_add' u u' := cocycles₁_ext_pushoutI
    (fun i g ↦ by simp [cocycles₁.coe_add (A := res (PushoutI.of i) A)])
    (fun h ↦ by simp)
  map_smul' r u := cocycles₁_ext_pushoutI
    (fun i g ↦ by simp [cocycles₁.coe_smul (A := res (PushoutI.of i) A), smul_sub])
    (fun h ↦ by simp)

variable {A} in
@[simp]
theorem pushoutIδCocycle_of (u : ι → Representation.invariants (A.ρ.comp (PushoutI.base φ)))
    (i : ι) (g : G i) :
    pushoutIδCocycle A u (PushoutI.of i g) = A.ρ (PushoutI.of i g) (u i) - u i := by
  simp [pushoutIδCocycle]

variable {A} in
@[simp]
theorem pushoutIδCocycle_base (u : ι → Representation.invariants (A.ρ.comp (PushoutI.base φ)))
    (h : H) : pushoutIδCocycle A u (PushoutI.base φ h) = 0 := by
  simp [pushoutIδCocycle]

/-- The connecting map $`\prod_i A^H \to H^1(\operatorname{PushoutI}(\varphi), A)` of the
Mayer–Vietoris sequence: the class of {name}`TauCeti.groupCohomology.pushoutIδCocycle`. -/
def pushoutIδ : (ι → Representation.invariants (A.ρ.comp (PushoutI.base φ))) →ₗ[k] H1 A :=
  (H1π A).hom ∘ₗ pushoutIδCocycle A

/-- The restriction
$`H^1(\operatorname{PushoutI}(\varphi), A) \to H^1(H, A) \times \prod_i H^1(G_i, A)` of the
Mayer–Vietoris sequence. -/
def pushoutIRes₁ : H1 A →ₗ[k] H1 (res (PushoutI.base φ) A) ×
    ∀ i, H1 (res (PushoutI.of (φ := φ) i) A) :=
  (map (PushoutI.base φ) (𝟙 _) 1).hom.prod
    (LinearMap.pi fun i ↦ (map (PushoutI.of (φ := φ) i) (𝟙 _) 1).hom)

variable {A}

theorem pushoutIδ_apply (u : ι → Representation.invariants (A.ρ.comp (PushoutI.base φ))) :
    pushoutIδ A u = H1π A (pushoutIδCocycle A u) :=
  (rfl)

theorem pushoutIRes₁_apply (x : H1 A) :
    pushoutIRes₁ A x =
      (map (PushoutI.base φ) (𝟙 _) 1 x, fun i ↦ map (PushoutI.of (φ := φ) i) (𝟙 _) 1 x) :=
  (rfl)

/-- *Exactness at $`\prod_i A^H`.* The connecting map kills a family $`u` exactly when it is a
family of differences $`a(i) - w` of an {lean}`H`-invariant $`w` and $`G_i`-invariant vectors
$`a(i)`. -/
theorem exact_pushoutIDiff₀_pushoutIδ :
    Function.Exact (Representation.pushoutIDiff₀ A.ρ) (pushoutIδ A) := by
  intro u
  rw [pushoutIδ_apply, H1π_eq_zero_iff, coboundaries₁, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    have hw' (x : PushoutI φ) : A.ρ x w - w = pushoutIδCocycle A u x := by
      rw [← d₀₁_hom_apply, hw]
    have hwH : w ∈ Representation.invariants (A.ρ.comp (PushoutI.base φ)) := fun h ↦ by
      simpa [sub_eq_zero] using hw' (PushoutI.base φ h)
    have ha (i : ι) : (u i : A) - w ∈ Representation.invariants (A.ρ.comp (PushoutI.of i)) :=
      (Representation.sub_mem_invariants_iff _).2 fun g ↦ by
        simpa using (hw' (PushoutI.of i g)).symm
    exact ⟨(⟨-w, neg_mem hwH⟩, fun i ↦ ⟨u i - w, ha i⟩), funext fun i ↦ Subtype.ext (by simp)⟩
  · rintro ⟨⟨w, a⟩, rfl⟩
    have hF : pushoutIδCocycle A (Representation.pushoutIDiff₀ A.ρ (w, a)) =
        d₀₁ToCocycles₁ A (-w) := by
      refine cocycles₁_ext_pushoutI (fun i g ↦ ?_) (fun h ↦ ?_)
      · have ha : A.ρ (PushoutI.of i g) (a i) = a i := (a i).property g
        simp [ha]
      · have hw : A.ρ (PushoutI.base φ h) w = w := w.property h
        simp [hw]
    exact ⟨-w, by rw [hF, coe_d₀₁ToCocycles₁]⟩

/-- *Exactness at $`H^1(\operatorname{PushoutI}(\varphi), A)`.* A class restricts to zero on the
base and on every factor exactly when it is in the image of the connecting map. -/
theorem exact_pushoutIδ_pushoutIRes₁ : Function.Exact (pushoutIδ A) (pushoutIRes₁ A) := by
  intro x
  simp only [pushoutIRes₁, LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, funext_iff, LinearMap.pi_apply, Pi.zero_apply]
  constructor
  · induction x using H1_induction_on with | h F => ?_
    simp only [H1π_comp_map_apply]
    rintro ⟨hb, ha⟩
    obtain ⟨b, hb⟩ := (H1π_eq_zero_iff _).1 hb
    choose a ha using fun i ↦ (H1π_eq_zero_iff _).1 (ha i)
    have hb' := apply_sub_eq_of_d₀₁_eq_mapCocycles₁ _ hb
    have ha' (i : ι) := apply_sub_eq_of_d₀₁_eq_mapCocycles₁ _ (ha i)
    have hu (i : ι) : a i - b ∈ Representation.invariants (A.ρ.comp (PushoutI.base φ)) :=
      (Representation.sub_mem_invariants_iff _).2 fun h ↦ by
        rw [MonoidHom.comp_apply, ← PushoutI.of_apply_eq_base φ i h, ha',
          PushoutI.of_apply_eq_base, hb']
    refine ⟨fun i ↦ ⟨a i - b, hu i⟩, ?_⟩
    rw [pushoutIδ_apply, H1π_eq_iff]
    have hF : pushoutIδCocycle A (fun i ↦ ⟨a i - b, hu i⟩) - F = d₀₁ToCocycles₁ A (-b) := by
      refine cocycles₁_ext_pushoutI (fun i g ↦ ?_) (fun h ↦ ?_)
      · simp [← ha' i g]
        abel
      · simp [← hb' h]
    exact ⟨-b, by rw [← cocycles₁.coe_sub, hF, coe_d₀₁ToCocycles₁]⟩
  · rintro ⟨u, rfl⟩
    simp only [pushoutIδ_apply, H1π_comp_map_apply]
    refine ⟨(H1π_eq_zero_iff _).2 ⟨0, ?_⟩, fun i ↦ (H1π_eq_zero_iff _).2 ⟨u i, ?_⟩⟩ <;>
      funext <;> rw [coe_mapCocycles₁] <;> simp

end Cohomology

section Finrank

variable [Field k] {A : Rep.{u} k (PushoutI φ)}

open Module in
/-- *The dimension of $`H^1` of an amalgamated product.* Over a field, for a finite-dimensional
representation {lean}`A` of {lean}`PushoutI φ` with a finite nonempty family of factors, if $`H^1`
of every factor vanishes then
$`\dim H^1(G, A) + \dim A^H + \sum_i \dim A^{G_i} = |\iota| \dim A^H + \dim A^G`. -/
theorem finrank_H1_pushoutI_add [Fintype ι] [Nonempty ι] [Module.Finite k A]
    (hG : ∀ i, Subsingleton (H1 (res (PushoutI.of (φ := φ) i) A))) :
    finrank k (H1 A) + finrank k (Representation.invariants (A.ρ.comp (PushoutI.base φ))) +
        ∑ i, finrank k (Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i))) =
      Fintype.card ι * finrank k (Representation.invariants (A.ρ.comp (PushoutI.base φ))) +
        finrank k A.ρ.invariants := by
  have hδ : LinearMap.range (pushoutIδ A) = ⊤ := by
    rw [← exact_pushoutIδ_pushoutIRes₁.linearMap_ker_eq, LinearMap.ker_eq_top]
    ext x
    · -- The restriction to the base factors through a factor `G i`, where `H¹` vanishes.
      obtain ⟨i⟩ := ‹Nonempty ι›
      induction x using H1_induction_on with | h F => ?_
      obtain ⟨a, ha⟩ := (H1π_eq_zero_iff _).1 <| (H1π_comp_map_apply (PushoutI.of (φ := φ) i)
        (𝟙 _) F).symm.trans (Subsingleton.elim (α := H1 (res (PushoutI.of (φ := φ) i) A)) _ 0)
      refine (H1π_comp_map_apply _ _ F).trans <| (H1π_eq_zero_iff _).2 ⟨a, funext fun h ↦ ?_⟩
      rw [coe_mapCocycles₁, d₀₁_hom_apply]
      simpa [← PushoutI.of_apply_eq_base φ i h] using
        apply_sub_eq_of_d₀₁_eq_mapCocycles₁ _ ha (φ i h)
    · exact Subsingleton.elim (α := H1 (res (PushoutI.of (φ := φ) _) A)) _ _
  have h₁ := LinearMap.finrank_range_add_finrank_ker (pushoutIδ A)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (Representation.pushoutIDiff₀ A.ρ)
  rw [hδ, finrank_top, exact_pushoutIDiff₀_pushoutIδ.linearMap_ker_eq] at h₁
  rw [(Representation.exact_pushoutIRes₀_pushoutIDiff₀ A.ρ).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Representation.pushoutIRes₀_injective A.ρ), finrank_prod,
    finrank_pi_fintype] at h₂
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₁
  omega

end Finrank

end TauCeti.groupCohomology
