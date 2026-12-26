/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import Mathlib.Topology.Algebra.Ring.Ideal
public import TauCeti.RingTheory.IntegralClosure.PowRelation
public import TauCeti.Topology.Algebra.IsUniformGroup.Subring
public import TauCeti.Topology.Algebra.Ring.Subring
import scripts.DocRoles

set_option doc.verso true

/-!
# Completions of nonarchimedean groups and rings

Facts about the Hausdorff completion that need only the additive, resp. ring, structure:
the closure of the image of an open additive subgroup is open, the kernel of the completion map
is the closure of the zero ideal, and integral closedness of an open subring survives completion.
The intrinsic completion of any subring is canonically the closure of its image in the ambient
completion.

They are stated here rather than alongside the Huber-ring theory that uses them, since none mentions
a pair of definition or an adic topology, and they live in the {name}`UniformSpace.Completion`
namespace of the construction they describe, or in the {name}`Subring` namespace for its intrinsic
completion, rather than in a TauCeti one.

The integral-closedness result is Huber's Lemma 2.4.3(iv), Wedhorn's Lemma 7.47(4): if $`G` is
_open_ and integrally closed in $`A`, the closure $`\hat{G}` of its image in $`\hat{A}` is
integrally closed in $`\hat{A}`. The proof below is Huber's. The integral closure $`H` of $`\hat{G}`
in $`\hat{A}` contains the open subring $`\hat{G}`, hence is open, so every neighbourhood of a point
of $`H` meets the image of $`A` inside $`H`. For such an image $`i(b)`, an integral relation over
$`\hat{G}` is perturbed one coefficient at a time into a relation whose coefficients come from $`G`;
openness of $`\hat{G}` keeps the value of the perturbed relation at $`i(b)` inside $`\hat{G}`, and
an open $`G` is closed, hence exactly the preimage of $`\hat{G}`, so that value is the image of an
element of $`G`. Subtracting it from the constant term leaves an integral relation for $`b` over
$`G`, so $`b \in G`, and $`i(b)` therefore lies in the image of $`G`.

## Main results

* {forward}`UniformSpace.Completion.isOpen_closure_image_coe`: the closure in $`\hat{A}` of the
  image of an open additive subgroup of $`A` is open, and
  {forward}`UniformSpace.Completion.isOpen_topologicalClosure_map_coeRingHom` says the same of an
  open subring.
* {forward}`UniformSpace.Completion.preimage_closure_image_coe`: for an _open_ subgroup $`G`, the
  preimage under {forward_lean}`A → Â` of the closure of the image of $`G` is $`G` itself. With the
  openness result above this is the bijection of Wedhorn's Example 5.33 between the open subgroups
  of $`A` and of {forward_lean}`Â`.
* {forward}`UniformSpace.Completion.ker_coeRingHom`: the kernel of $`A \to \hat{A}` is the closure
  of $`\bot`.
* {forward}`Subring.completionEquivClosure`: the completion of a subring is isomorphic to the
  closure of its image in the ambient completion. It uses Mathlib's
  {name (full := UniformSpace.Completion.isUniformInducing_extension)}`Completion.isUniformInducing_extension`
  and {name}`IsUniformEmbedding.isClosedEmbedding`.
* {forward}`UniformSpace.Completion.isIntegrallyClosedIn_topologicalClosure_map_coeRingHom`: Huber's
  Lemma 2.4.3(iv), the closure in $`\hat{A}` of the image of an open subring of $`A` integrally
  closed in $`A` is integrally closed in $`\hat{A}`.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Proposition and Definition 5.32 and Example 5.33,
  for the completion of a topological group and ring;
  {forward (full := UniformSpace.Completion.ker_coeRingHom)}`ker_coeRingHom` is the statement there
  that the completion map has kernel {lean}`closure {0}`. Lemma 7.47(4) there is the statement that
  integral closedness of an open subring survives completion.
* R. Huber, _Bewertungsspektrum und rigide Geometrie_, Regensburger Mathematische Schriften 23,
  Universität Regensburg, 1993, Lemma 2.4.3(iv), whose proof
  {forward}`UniformSpace.Completion.isIntegrallyClosedIn_topologicalClosure_map_coeRingHom` follows.
* Mathlib's {module}`Mathlib.Topology.Algebra.Nonarchimedean.Completion`, whose openness proof runs
  the same argument these proofs follow: first
  {name (full := IsDenseInducing.closure_image_mem_nhds)}`closure_image_mem_nhds`, then
  {name (full := AddSubgroup.isOpen_of_mem_nhds)}`isOpen_of_mem_nhds`.
-/

public section

open UniformSpace

namespace UniformSpace.Completion

section AddGroup

variable {A : Type*} [AddGroup A] [UniformSpace A]

/-- The closure in the completion of the image of an open additive subgroup is open. Only the
additive structure is involved. -/
theorem isOpen_closure_image_coe [IsUniformAddGroup A] {G : AddSubgroup A}
    (hG : IsOpen (G : Set A)) :
    IsOpen (closure (((↑) : A → Completion A) '' (G : Set A))) := by
  have hmem := Completion.isDenseInducing_coe.closure_image_mem_nhds (hG.mem_nhds G.zero_mem)
  rw [Completion.coe_zero] at hmem
  exact AddSubgroup.isOpen_of_mem_nhds ((G.map Completion.toCompl).topologicalClosure) hmem

/-- *An open additive subgroup is recovered from the closure of its image.* For {lean}`G` open, the
preimage under {forward_lean}`A → Â` of the closure of the image of {lean}`G` is {lean}`G` itself.

For a uniform additive group, this is the injectivity half of the bijection
$`G \mapsto \operatorname{closure}(\iota(G))` between the open subgroups of {lean}`A` and those of
{forward_lean}`Â` (Wedhorn, Example 5.33); {name}`isOpen_closure_image_coe` says the map lands in
open subgroups. No separation assumption on {lean}`A` is needed. Separate continuity of addition
suffices for this preimage equality: an open subgroup is closed, and the completion map induces the
topology on {lean}`A`. -/
theorem preimage_closure_image_coe [SeparatelyContinuousAdd A] {G : AddSubgroup A}
    (hG : IsOpen (G : Set A)) :
    ((↑) : A → Completion A) ⁻¹' closure (((↑) : A → Completion A) '' (G : Set A))
      = (G : Set A) := by
  rw [← Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image]
  exact (AddSubgroup.isClosed_of_isOpen G hG).closure_eq

end AddGroup

section Ring

variable {A : Type*} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

/-- The completion map (the ring homomorphism from $`A` to $`\hat{A}`), read as a function, is the
coercion $`A \to \hat{A}`. Mathlib's
{name (scope := "Mathlib.Order.Filter.Germ.Basic")}`Filter.Germ.coe_coeRingHom` is the same
statement for germs. -/
@[simp]
theorem coe_coeRingHom :
    ⇑(Completion.coeRingHom : A →+* Completion A) = ((↑) : A → Completion A) := (rfl)

/-- The kernel of the completion map $`A \to \hat{A}` is the closure of the zero ideal. -/
theorem ker_coeRingHom :
    RingHom.ker (Completion.coeRingHom : A →+* Completion A) = (⊥ : Ideal A).closure := by
  ext x
  rw [RingHom.mem_ker, ← SetLike.mem_coe, Ideal.coe_closure,
    Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image]
  simp

/-- The closure $`\hat{G}` in $`\hat{A}` of the image of a subring {lean}`G` of {lean}`A` is, as a
set, the closure of the image of {lean}`G` under the completion coercion. This unfolds
{name}`Subring.topologicalClosure` and {name}`Subring.map` in one step; it is how every argument
below passes between $`\hat{G}` and that closure. -/
theorem coe_topologicalClosure_map_coeRingHom (G : Subring A) :
    ((G.map Completion.coeRingHom).topologicalClosure : Set (Completion A))
      = closure (((↑) : A → Completion A) '' (G : Set A)) := by
  rw [Subring.coe_topologicalClosure, Subring.coe_map, coe_coeRingHom]

/-- Membership in the closure $`\hat{G}` in $`\hat{A}` of the image of a subring {lean}`G` of
{lean}`A`, in the form the {name}`closure` API consumes. This is the membership half of the pair
whose coercion half is {name}`coe_topologicalClosure_map_coeRingHom` above; the proofs below pass
between the two forms at three separate sites. -/
@[simp]
theorem mem_topologicalClosure_map_coeRingHom_iff {G : Subring A} {x : Completion A} :
    x ∈ (G.map Completion.coeRingHom).topologicalClosure
      ↔ x ∈ closure (((↑) : A → Completion A) '' (G : Set A)) := by
  rw [← SetLike.mem_coe, coe_topologicalClosure_map_coeRingHom]

/-- The closure in $`\hat{A}` of the image of an open subring of {lean}`A` is open: the subring form
of {name}`isOpen_closure_image_coe`. -/
theorem isOpen_topologicalClosure_map_coeRingHom {G : Subring A} (hG : IsOpen (G : Set A)) :
    IsOpen ((G.map Completion.coeRingHom).topologicalClosure : Set (Completion A)) := by
  rw [coe_topologicalClosure_map_coeRingHom, ← Subring.coe_toAddSubgroup]
  exact isOpen_closure_image_coe (G := G.toAddSubgroup) (by rwa [Subring.coe_toAddSubgroup])

end Ring

section IntegrallyClosed

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

/-- The one analytic step of Huber's Lemma 2.4.3(iv): an element {lean}`y` of the closure $`\hat{G}`
of the image of an _open_ subring {lean}`G` can be replaced by the image of an element of {lean}`G`
so closely that $`\hat{G}` still absorbs the error after it is multiplied by an arbitrary {lean}`z`.

Openness is exactly what is used: it makes $`\hat{G}` a neighbourhood of zero, so multiplication by
{lean}`z` carries a small enough neighbourhood of {lean}`y` back into $`\hat{G}`, and {lean}`y` lies
in the closure of the image of {lean}`G`, which supplies a point of that neighbourhood. -/
private theorem exists_mem_coe_sub_mul_mem_topologicalClosure {G : Subring A}
    (hG : IsOpen (G : Set A)) {y : Completion A}
    (hy : y ∈ (G.map Completion.coeRingHom).topologicalClosure) (z : Completion A) :
    ∃ d ∈ G, ((d : Completion A) - y) * z ∈ (G.map Completion.coeRingHom).topologicalClosure := by
  have hVopen : IsOpen ((fun w : Completion A ↦ (w - y) * z) ⁻¹'
      ((G.map Completion.coeRingHom).topologicalClosure : Set (Completion A))) :=
    (isOpen_topologicalClosure_map_coeRingHom hG).preimage (by fun_prop)
  have hyV : y ∈ (fun w : Completion A ↦ (w - y) * z) ⁻¹'
      ((G.map Completion.coeRingHom).topologicalClosure : Set (Completion A)) := by
    simp only [Set.mem_preimage, sub_self, zero_mul, SetLike.mem_coe]
    exact Subring.zero_mem _
  obtain ⟨_, hw, d, hdG, rfl⟩ :=
    mem_closure_iff.mp
      (mem_topologicalClosure_map_coeRingHom_iff.mp hy) _ hVopen hyV
  exact ⟨d, hdG, hw⟩

/-- Huber's Lemma 2.4.3(iv) for a single element of {lean}`A`: if the image in $`\hat{A}` of
$`b : A` is integral over the closure $`\hat{G}` of the image of an open subring {lean}`G`, then
{lean}`b` is already integral over {lean}`G`.

An integral relation for the image of {lean}`b` over $`\hat{G}` is perturbed one coefficient at a
time by {name}`exists_mem_coe_sub_mul_mem_topologicalClosure`, which leaves the value of the
relation at the image of {lean}`b` inside $`\hat{G}`. Being open, {lean}`G` is closed, hence exactly
the preimage of $`\hat{G}`
({name (full := Topology.IsInducing.closure_eq_preimage_closure_image)}`IsInducing.closure_eq_preimage_closure_image`),
so that value is the image of an element of {lean}`G`; subtracting it from the constant term turns
the perturbed relation into one over {lean}`G`. -/
private theorem isIntegral_of_isIntegral_topologicalClosure_coe {G : Subring A}
    (hG : IsOpen (G : Set A)) {b : A}
    (hb : IsIntegral ((G.map Completion.coeRingHom).topologicalClosure) (b : Completion A)) :
    IsIntegral G b := by
  -- the pointwise form of `coe_coeRingHom`, which is what exposes `map_sum` and friends
  have hcoe (y : A) : (y : Completion A) = Completion.coeRingHom y :=
    congrFun coe_coeRingHom.symm y
  -- an open subring is closed, and the completion map is inducing, so the closure of the image
  -- pulls back to `G` itself
  have hpre : ((↑) : A → Completion A) ⁻¹'
      ((G.map Completion.coeRingHom).topologicalClosure : Set (Completion A)) = (G : Set A) := by
    rw [coe_topologicalClosure_map_coeRingHom]
    exact preimage_closure_image_coe (G := G.toAddSubgroup) hG
  obtain ⟨n, c, hcmem, hc⟩ := TauCeti.isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mp hb
  choose! d hdG hd using fun (i : ℕ) (hi : i < n + 1) ↦
    exists_mem_coe_sub_mul_mem_topologicalClosure hG (hcmem i hi) ((b : Completion A) ^ i)
  obtain ⟨e, hedef⟩ : ∃ e : A, e = b ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), d i * b ^ i := ⟨_, rfl⟩
  -- the perturbed relation evaluates inside `Ĝ`, so its value comes from `G`
  have hecoe : (e : Completion A)
      = ∑ i ∈ Finset.range (n + 1), ((d i : Completion A) - c i) * (b : Completion A) ^ i := by
    simp only [hedef, hcoe, map_add, map_pow, map_sum, map_mul, sub_mul,
      Finset.sum_sub_distrib] at hc ⊢
    linear_combination hc
  have heG : e ∈ G := by
    rw [← SetLike.mem_coe, ← hpre, Set.mem_preimage, SetLike.mem_coe, hecoe]
    exact Subring.sum_mem _ fun i hi ↦ hd i (Finset.mem_range.mp hi)
  -- subtracting that value from the constant term leaves a relation for `b` over `G`
  have harith : b ^ (n + 1)
      + ((∑ i ∈ Finset.range n, d (i + 1) * b ^ (i + 1)) + (d 0 - e) * b ^ 0) = 0 := by
    rw [hedef, Finset.sum_range_succ']
    ring
  refine TauCeti.isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mpr
    ⟨n, fun i ↦ Nat.casesOn i (d 0 - e) fun j ↦ d (j + 1), ?_, ?_⟩
  · rintro (_ | j) hi
    · exact sub_mem (hdG 0 hi) heG
    · exact hdG (j + 1) hi
  · rwa [Finset.sum_range_succ']

/-- *Huber's Lemma 2.4.3(iv)*: the closure in $`\hat{A}` of the image of an open subring {lean}`G`
of {lean}`A` that is integrally closed in {lean}`A` is integrally closed in $`\hat{A}`. -/
theorem isIntegrallyClosedIn_topologicalClosure_map_coeRingHom {G : Subring A}
    (hG : IsOpen (G : Set A)) [IsIntegrallyClosedIn G A] :
    IsIntegrallyClosedIn ((G.map Completion.coeRingHom).topologicalClosure) (Completion A) := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun a ha ↦ ?_
  -- the integral closure `H` of `Ĝ` is a subring containing the open `Ĝ`, hence is itself open
  have hHopen := isOpen_integralClosure_toSubring (isOpen_topologicalClosure_map_coeRingHom hG)
  -- so it is enough to meet the image of `G` in every neighbourhood `t` of `a`
  rw [mem_topologicalClosure_map_coeRingHom_iff]
  refine mem_closure_iff_nhds.mpr fun t ht ↦ ?_
  -- density supplies a `b : A` whose image lies in `t` and, being in the open `H`, is integral
  obtain ⟨b, hb⟩ := Completion.denseRange_coe.mem_nhds (Filter.inter_mem ht
    (hHopen.mem_nhds (Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff _ _).mpr ha))))
  exact ⟨(b : Completion A), hb.1, b, Subring.isIntegrallyClosedIn_iff.mp ‹_›
    (isIntegral_of_isIntegral_topologicalClosure_coe hG
      ((mem_integralClosure_iff _ _).mp (Subalgebra.mem_toSubring.mp hb.2))), rfl⟩

end IntegrallyClosed

end UniformSpace.Completion

namespace Subring

open UniformSpace

variable {A : Type*} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

/-- Completion preserves the uniform embedding of a subring into its ambient ring. -/
theorem isUniformEmbedding_mapRingHom_subtype (G : Subring A) :
    IsUniformEmbedding (Completion.mapRingHom G.subtype (by fun_prop)) := by
  exact (Completion.isUniformInducing_extension
    ((Completion.isUniformInducing_coe A).comp
      isUniformEmbedding_subtypeVal.isUniformInducing)).isUniformEmbedding

/-- The image of the completion of a subring is the closure of its image in the ambient
completion. No openness or separation assumption on the original ring is needed. -/
theorem range_mapRingHom_subtype (G : Subring A) :
    Set.range (Completion.mapRingHom G.subtype (by fun_prop)) =
      ((G.map Completion.coeRingHom).topologicalClosure : Set (Completion A)) := by
  let f := Completion.mapRingHom G.subtype (by fun_prop)
  have h := G.isUniformEmbedding_mapRingHom_subtype.isClosedEmbedding.closure_image_eq
    (Set.range ((↑) : G → Completion G))
  rw [Completion.denseRange_coe.closure_range, Set.image_univ, ← Set.range_comp] at h
  have heq : f ∘ ((↑) : G → Completion G) = fun b : G ↦ ((b : A) : Completion A) := by
    funext b
    exact Completion.mapRingHom_coe (f := G.subtype) (by fun_prop) b
  rw [heq] at h
  rw [Completion.coe_topologicalClosure_map_coeRingHom, Set.image_eq_range]
  exact h.symm

/-- The completion of a subring is canonically isomorphic to the closure of its image in the
completion of the ambient ring. This identifies the intrinsic completion with the concrete
closed subring used in geometric constructions. -/
noncomputable def completionEquivClosure (G : Subring A) :
    Completion G ≃+* (G.map Completion.coeRingHom).topologicalClosure :=
  RingEquiv.ofBijective
    ((Completion.mapRingHom G.subtype (by fun_prop)).codRestrict _ fun x ↦
      by
        rw [← SetLike.mem_coe, ← G.range_mapRingHom_subtype]
        exact Set.mem_range_self x)
    ⟨fun _ _ h ↦ G.isUniformEmbedding_mapRingHom_subtype.injective (congrArg Subtype.val h),
      fun x ↦ by
        have hx : (x : Completion A) ∈ Set.range
            (Completion.mapRingHom G.subtype (by fun_prop)) := by
          rw [G.range_mapRingHom_subtype]
          exact x.property
        obtain ⟨y, hy⟩ := hx
        exact ⟨y, Subtype.ext hy⟩⟩

/-- The closure comparison agrees with the completed inclusion. -/
@[simp] theorem coe_completionEquivClosure (G : Subring A) (x : Completion G) :
    (G.completionEquivClosure x : Completion A) =
      Completion.mapRingHom G.subtype (by fun_prop) x := (rfl)

/-- On the original subring, the closure comparison is the ambient completion map. -/
@[simp↓] theorem coe_completionEquivClosure_coe (G : Subring A) (b : G) :
    (G.completionEquivClosure (b : Completion G) : Completion A) = ((b : A) : Completion A) := by
  rw [G.coe_completionEquivClosure, Completion.mapRingHom_coe]
  rfl

end Subring
