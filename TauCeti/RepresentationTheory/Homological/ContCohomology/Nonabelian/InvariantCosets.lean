/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact sequence of continuous nonabelian $`H^1` for a subgroup

Let a group $`G` with a topology act on topological groups $`A` and $`B` by automorphisms, and let
$`i` from $`A` to $`B` be a $`G`-equivariant continuous homomorphism which is a topological
embedding. The image $`i(A)` is a $`G`-stable subgroup of $`B`, but it need *not be normal*, so
there is no quotient group. The left coset space $`B / i(A)` is still a set on which $`G` acts, by
$`g \cdot [b] = [g \cdot b]`, and this file proves that the sequence of pointed sets

$`1 \to A^G \to B^G \to (B / i(A))^G \to H^1(G, A) \to H^1(G, B)`

is exact at $`B^G`, at $`(B / i(A))^G` and at $`H^1(G, A)`, and describes the fibres of the
connecting map $`(B / i(A))^G \to H^1(G, A)`. Exactness at $`A^G`, injectivity of $`A^G \to B^G`, is
immediate from injectivity of $`i` and is not stated as a lemma. The invariant cosets and the coset
map are defined for any equivariant homomorphism $`f` from $`A` to $`B` of groups with an action of
a monoid $`G`, with no topology; the connecting map uses $`f = i`.

A coset $`[b]` is fixed by $`G` exactly when $`b^{-1} \cdot g \cdot b` lies in $`i(A)` for every
$`g` ({forward}`TauCeti.NonabelianH1.mk_mem_invariantCosets_iff`). Then
$`g \mapsto b^{-1} \cdot g \cdot b` lifts uniquely to a continuous cocycle $`c_b` of $`A`, the
*connecting cocycle* {forward}`TauCeti.NonabelianH1.Cocycle.connecting`. Changing $`b` to
$`b \cdot i(a)` twists $`c_b` by $`a`, so its class depends only on the coset $`[b]`, and this
defines the connecting map. No continuous section of $`B \to B / i(A)` is needed: continuity of
$`c_b` comes from the embedding $`i`.

* At $`B^G`: a fixed point of $`B` has the base coset exactly when it comes from a fixed point of
  $`A` ({forward}`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_one_iff`); more generally
  two fixed points of $`B` have the same coset exactly when they differ by a fixed point of $`A`
  ({forward}`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_iff`).
* At $`(B / i(A))^G`: the class $`\delta q` is the base point exactly when the coset $`q` has a
  fixed representative; more generally the fibres of $`\delta` are the orbits of $`B^G` acting on
  the cosets by left multiplication ({forward}`TauCeti.NonabelianH1.connecting_eq_connecting_iff`).
* At $`H^1(G, A)`: a class is killed in $`H^1(G, B)` exactly when it is a connecting class.

For a normal subgroup the same sequence is the beginning of the exact sequence of
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence`.
The non-normal case is needed for the subgroup $`U(\mathbb{Q}_p) \le U(B_{\mathrm{cris}})` of points
of a unipotent group: the image of its connecting map is the set of crystalline classes in
$`H^1(G, U(\mathbb{Q}_p))` (Kim, 2009). Unlike the normal case, $`(B / i(A))^G` carries no group
structure, and only $`B^G` acts on it.

## Main definitions

* {forward}`TauCeti.NonabelianH1.Cocycle.connecting`: the connecting cocycle $`c_b` of an element
  $`b` whose coset is invariant, with $`i(c_b(g)) = b^{-1} \cdot g \cdot b`.
* {forward}`TauCeti.NonabelianH1.invariantCosets`: the $`G`-invariant left cosets $`(B / f(A))^G` of
  the range of an equivariant homomorphism $`f`.
* {forward}`TauCeti.NonabelianH1.invariantCoset`: the coset map $`B^G \to (B / f(A))^G`.
* {forward}`TauCeti.NonabelianH1.connecting`: the connecting map $`(B / i(A))^G \to H^1(G, A)`.

## Main results

* {forward}`TauCeti.NonabelianH1.mk_connecting_eq_mk_connecting_iff`: two connecting cocycles are
  cohomologous exactly when their lifts satisfy $`b' = t \cdot b \cdot i(a)` with $`t` fixed by
  $`G`.
* {forward}`TauCeti.NonabelianH1.mk_connecting_eq_one_iff`: a connecting class is the base point
  exactly when the coset $`b\, i(A)` contains a fixed point of $`B`.
* {forward}`TauCeti.NonabelianH1.map_eq_one_iff_exists_connecting`: a class of $`H^1(G, A)` is
  killed in $`H^1(G, B)` exactly when it is the class of a connecting cocycle.
* {forward}`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_one_iff`: exactness at $`B^G`.
* {forward}`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_iff`: the fibres of the coset map
  $`B^G \to (B / f(A))^G` are the $`A^G`-orbits.
* {forward}`TauCeti.NonabelianH1.connecting_eq_one_iff`: exactness at $`(B / i(A))^G`.
* {forward}`TauCeti.NonabelianH1.connecting_eq_connecting_iff`: the fibres of the connecting map are
  the orbits of $`B^G`.
* {forward}`TauCeti.NonabelianH1.map_eq_one_iff_mem_range_connecting`: exactness at $`H^1(G, A)`.

## References

* J.-P. Serre, _Galois Cohomology_, Springer, 1997, I.5.4, the exact sequence associated to a
  subgroup.
* M. Kim, _The motivic fundamental group of $`P^1 \setminus \{0, 1, \infty\}` and the theorem of
  Siegel_, Invent. Math. 161 (2005), §1.
* M. Kim, _The unipotent Albanese map and Selmer varieties for curves_, Publ. RIMS 45 (2009),
  §2.
-/

public section

open Topology

namespace TauCeti

namespace NonabelianH1

section InvariantCosets

variable {G A B : Type*} [Monoid G] [Group A] [MulDistribMulAction G A]
  [Group B] [MulDistribMulAction G B] (f : A →* B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a)

/-- The *{lean}`G`-invariant left cosets* $`(B / f(A))^G` of the range of an equivariant
homomorphism {lean}`f`, for the action $`g \cdot [b] = [g \cdot b]` of
{name}`MonoidHom.quotientAction_range`. The range need not be normal. -/
def invariantCosets : Set (B ⧸ f.range) :=
  haveI := MonoidHom.quotientAction_range f hf
  MulAction.fixedPoints G (B ⧸ f.range)

/-- The invariant cosets are the fixed points of the action of {lean}`G` on the cosets. -/
theorem invariantCosets_def :
    haveI := MonoidHom.quotientAction_range f hf
    invariantCosets f hf = MulAction.fixedPoints G (B ⧸ f.range) :=
  (rfl)

/-- The coset $`[b]` is invariant exactly when $`b^{-1} \cdot g \cdot b` lies in $`f(A)` for every
$`g`. -/
theorem mk_mem_invariantCosets_iff {b : B} :
    (b : B ⧸ f.range) ∈ invariantCosets f hf ↔ ∀ g : G, b⁻¹ * g • b ∈ f.range := by
  have := MonoidHom.quotientAction_range f hf
  simp only [invariantCosets_def, MulAction.mem_fixedPoints, MulAction.Quotient.smul_mk]
  exact forall_congr' fun g ↦ by rw [eq_comm, QuotientGroup.eq]

/-- The *coset map* $`B^G \to (B / f(A))^G`, sending a fixed point of {lean}`B` to its left coset.
-/
def invariantCoset (b : FixedPoints.subgroup G B) : invariantCosets f hf :=
  ⟨(b : B), (mk_mem_invariantCosets_iff f hf).mpr fun g ↦ by
    rw [(FixedPoints.mem_subgroup G B _).mp b.property g, inv_mul_cancel]
    exact one_mem _⟩

/-- The coset map sends a fixed point {lean}`b` to its coset $`[b]`. -/
@[simp]
theorem coe_invariantCoset (b : FixedPoints.subgroup G B) :
    (invariantCoset f hf b : B ⧸ f.range) = ((b : B) : B ⧸ f.range) :=
  (rfl)

/-- *The fibres of the coset map $`B^G \to (B / f(A))^G`* are the orbits of $`A^G` acting by right
multiplication through {lean}`f`. -/
theorem invariantCoset_eq_invariantCoset_iff (hinj : Function.Injective f)
    {b b' : FixedPoints.subgroup G B} :
    invariantCoset f hf b = invariantCoset f hf b' ↔
      ∃ a ∈ FixedPoints.subgroup G A, (b : B) * f a = b' := by
  have hb := (FixedPoints.mem_subgroup G B _).mp b.property
  have hb' := (FixedPoints.mem_subgroup G B _).mp b'.property
  rw [Subtype.ext_iff, coe_invariantCoset, coe_invariantCoset, QuotientGroup.eq,
    MonoidHom.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, (FixedPoints.mem_subgroup G A a).mpr fun g ↦ hinj ?_,
      by rw [ha, mul_inv_cancel_left]⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, by rw [← ha, inv_mul_cancel_left]⟩⟩
  rw [hf, ha, smul_mul', smul_inv', hb, hb']

/-- *Exactness at $`B^G`*: a fixed point of {lean}`B` has the base coset $`[1]` exactly when it
comes from a fixed point of {lean}`A`. -/
theorem invariantCoset_eq_invariantCoset_one_iff (hinj : Function.Injective f)
    {b : FixedPoints.subgroup G B} :
    invariantCoset f hf b = invariantCoset f hf 1 ↔ ∃ a ∈ FixedPoints.subgroup G A, f a = b := by
  rw [eq_comm, invariantCoset_eq_invariantCoset_iff f hf hinj]
  simp

end InvariantCosets

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  {i : A →ₜ* B} (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a)

include h in
/-- The equivariance of {lean}`i`, from the compatibility {lean}`h` of the pair
{lean}`(ContinuousMonoidHom.id G, i)` taken by {name}`TauCeti.NonabelianH1.map`. -/
protected theorem map_smul (g : G) (a : A) : i (g • a) = g • i a := by
  simpa using h g a

variable [ContinuousMul B] [ContinuousSMul G B]

namespace Cocycle

variable (hi : IsEmbedding i)

/-- The *connecting cocycle* $`c_b` of $`b : B` whose left coset $`b\, i(A)` is {lean}`G`-invariant:
the unique continuous cocycle of {lean}`A` with $`i(c_b(g)) = b^{-1} \cdot g \cdot b`
({forward}`TauCeti.NonabelianH1.Cocycle.eq_connecting_iff`). -/
noncomputable def connecting (b : B) (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i) : Cocycle G A :=
  ((1 : Cocycle G B).twist b).liftOfMemRange i hi h fun g ↦ by simpa using hb g

variable {b : B} (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i)

/-- The defining property of the connecting cocycle: $`i(c_b(g)) = b^{-1} \cdot g \cdot b`. -/
@[simp]
theorem apply_connecting (g : G) : i (connecting h hi b hb g) = b⁻¹ * g • b := by
  simp [connecting]

/-- A cocycle of {lean}`A` is the connecting cocycle of {lean}`b` exactly when $`i \circ c` is
$`g \mapsto b^{-1} \cdot g \cdot b`. -/
theorem eq_connecting_iff {c : Cocycle G A} :
    c = connecting h hi b hb ↔ ∀ g, i (c g) = b⁻¹ * g • b := by
  refine ⟨?_, fun hc ↦ ext fun g ↦ hi.injective ?_⟩
  · rintro rfl
    exact apply_connecting h hi hb
  · rw [hc, apply_connecting]

/-- The connecting cocycle of a fixed point of {lean}`B` is trivial. -/
theorem connecting_eq_one (hfix : b ∈ FixedPoints.subgroup G B) : connecting h hi b hb = 1 := by
  have hfix' := (FixedPoints.mem_subgroup G B b).mp hfix
  exact ((eq_connecting_iff h hi hb).mpr fun g ↦ by simp [hfix']).symm

/-- The image in {lean}`B` of the connecting cocycle of {lean}`b` is the twist of the trivial
cocycle by {lean}`b`, the coboundary $`g \mapsto b^{-1} \cdot g \cdot b`. -/
@[simp]
theorem map_connecting :
    (connecting h hi b hb).map (ContinuousMonoidHom.id G) i h = (1 : Cocycle G B).twist b :=
  map_liftOfMemRange i hi h _ _

/-- *Change of lift*: replacing {lean}`b` by {lean}`b * i a` twists the connecting cocycle by
{lean}`a`. -/
theorem connecting_mul_apply (a : A) (hba : ∀ g : G, (b * i a)⁻¹ * g • (b * i a) ∈ Set.range i)
    (g : G) : connecting h hi (b * i a) hba g = a⁻¹ * connecting h hi b hb g * g • a :=
  hi.injective <| by simp [NonabelianH1.map_smul h, smul_mul', mul_assoc]

end Cocycle

variable (hi : IsEmbedding i) {b : B} (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i)

/-- The class of the connecting cocycle depends only on the coset $`b\, i(A)`. -/
theorem mk_connecting_mul (a : A) (hba : ∀ g : G, (b * i a)⁻¹ * g • (b * i a) ∈ Set.range i) :
    mk (Cocycle.connecting h hi (b * i a) hba) = mk (Cocycle.connecting h hi b hb) :=
  (mk_eq_mk_iff.mpr ⟨a, Cocycle.connecting_mul_apply h hi hb a hba⟩).symm

/-- A connecting class is killed in $`H^1(G, B)`: its image is the class of the coboundary
$`g \mapsto b^{-1} \cdot g \cdot b`. -/
theorem map_mk_connecting :
    map (ContinuousMonoidHom.id G) i h (mk (Cocycle.connecting h hi b hb)) = 1 := by
  simp

/-- *Fibres of the connecting class*: the connecting classes of {lean}`b` and {lean}`b'` agree
exactly when $`b' = t \cdot b \cdot i(a)` for a fixed point $`t` of {lean}`B` and some $`a : A`. -/
theorem mk_connecting_eq_mk_connecting_iff {b' : B}
    (hb' : ∀ g : G, b'⁻¹ * g • b' ∈ Set.range i) :
    mk (Cocycle.connecting h hi b hb) = mk (Cocycle.connecting h hi b' hb') ↔
      ∃ t ∈ FixedPoints.subgroup G B, ∃ a : A, b' = t * b * i a := by
  rw [mk_eq_mk_iff]
  constructor
  · -- From `b'⁻¹ * g • b' = (i a)⁻¹ * b⁻¹ * g • b * g • i a`, `t = b' * (i a)⁻¹ * b⁻¹` is fixed.
    rintro ⟨a, ha⟩
    refine ⟨b' * (i a)⁻¹ * b⁻¹, (FixedPoints.mem_subgroup G B _).mpr fun g ↦ ?_, a, by group⟩
    have hg := congrArg i (ha g)
    simp only [Cocycle.apply_connecting, map_mul, map_inv, NonabelianH1.map_smul h] at hg
    have hgb' : g • b' = b' * ((i a)⁻¹ * (b⁻¹ * g • b) * g • i a) := by
      rw [← hg]
      group
    simp only [smul_mul', smul_inv', hgb']
    group
  · rintro ⟨t, ht, a, rfl⟩
    have ht' := (FixedPoints.mem_subgroup G B t).mp ht
    refine ⟨a, fun g ↦ hi.injective ?_⟩
    simp only [Cocycle.apply_connecting, map_mul, map_inv, NonabelianH1.map_smul h, smul_mul', ht']
    group

/-- *Trivial connecting classes*: the connecting class of {lean}`b` is the base point exactly when
the coset $`b\, i(A)` contains a fixed point of {lean}`B`. -/
theorem mk_connecting_eq_one_iff :
    mk (Cocycle.connecting h hi b hb) = 1 ↔ ∃ a : A, b * i a ∈ FixedPoints.subgroup G B := by
  -- The base point is the connecting class of `1`, so this is the fibre of the class of `1`.
  have h1 : ∀ g : G, (1 : B)⁻¹ * g • (1 : B) ∈ Set.range i := fun g ↦ ⟨1, by simp⟩
  rw [← mk_one, ← Cocycle.connecting_eq_one h hi h1 (one_mem _), eq_comm,
    mk_connecting_eq_mk_connecting_iff]
  refine ⟨fun ⟨t, ht, a, hb⟩ ↦ ⟨a⁻¹, by simpa [hb, mul_assoc] using ht⟩,
    fun ⟨a, ha⟩ ↦ ⟨_, ha, a⁻¹, by simp [mul_assoc]⟩⟩

/-- *The kernel of $`H^1(G, A) \to H^1(G, B)`*: a class is killed in $`H^1(G, B)` exactly when it is
the class of a connecting cocycle. -/
theorem map_eq_one_iff_exists_connecting {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h x = 1 ↔
      ∃ (b : B) (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i),
        mk (Cocycle.connecting h hi b hb) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hx⟩ ↦ hx ▸ map_mk_connecting h hi hb⟩
  induction x using induction_on with | mk c =>
  rw [map_mk, mk_eq_one_iff] at hx
  obtain ⟨b, hc⟩ := hx
  simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun] at hc
  exact ⟨b, fun g ↦ ⟨c g, hc g⟩, congrArg mk ((Cocycle.eq_connecting_iff h hi _).mpr hc).symm⟩

/-- The connecting cocycles of two representatives of the same coset have the same class. -/
private theorem mk_connecting_eq_of_mk_eq {b' : B}
    (hb' : ∀ g : G, b'⁻¹ * g • b' ∈ Set.range i)
    (hbb' : (b : B ⧸ (i : A →* B).range) = b') :
    mk (Cocycle.connecting h hi b hb) = mk (Cocycle.connecting h hi b' hb') := by
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hbb')
  rw [MonoidHom.coe_ofClass] at ha
  obtain rfl : b' = b * i a := by rw [ha, mul_inv_cancel_left]
  exact (mk_connecting_mul h hi hb a hb').symm

/-- The *connecting map* $`(B / i(A))^G \to H^1(G, A)`, sending an invariant coset $`[b]` to the
class of the connecting cocycle $`g \mapsto b^{-1} \cdot g \cdot b`
({forward}`TauCeti.NonabelianH1.connecting_eq_mk`). -/
noncomputable def connecting (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    NonabelianH1 G A :=
  mk (Cocycle.connecting h hi (q : B ⧸ (i : A →* B).range).out fun g ↦ by
    simpa using (mk_mem_invariantCosets_iff _ (NonabelianH1.map_smul h)).mp
      (by rw [QuotientGroup.out_eq']; exact q.property) g)

/-- The connecting map on a representative: $`\delta [b]` is the class of the connecting cocycle of
any representative {lean}`b`. -/
theorem connecting_eq_mk {q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)}
    (hbq : (b : B ⧸ (i : A →* B).range) = q) :
    connecting h hi q = mk (Cocycle.connecting h hi b hb) :=
  mk_connecting_eq_of_mk_eq h hi _ hb (by rw [QuotientGroup.out_eq', hbq])

/-- The connecting map sends the coset of a fixed point of {lean}`B` to the base point. -/
@[simp]
theorem connecting_invariantCoset (t : FixedPoints.subgroup G B) :
    connecting h hi (invariantCoset (i : A →* B) (NonabelianH1.map_smul h) t) = 1 := by
  have ht := (FixedPoints.mem_subgroup G B _).mp t.property
  rw [connecting_eq_mk h hi (b := t) (fun g ↦ ⟨1, by simp [ht]⟩) rfl]
  exact (congrArg mk (Cocycle.connecting_eq_one h hi _ t.property)).trans mk_one

/-- *Exactness at $`(B / i(A))^G`*: the connecting map sends an invariant coset to the base point
exactly when the coset has a representative fixed by {lean}`G`. -/
theorem connecting_eq_one_iff {q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)} :
    connecting h hi q = 1 ↔
      q ∈ Set.range (invariantCoset (i : A →* B) (NonabelianH1.map_smul h)) := by
  refine ⟨fun hq ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ connecting_invariantCoset h hi t⟩
  rw [connecting, mk_connecting_eq_one_iff] at hq
  obtain ⟨a, ha⟩ := hq
  refine ⟨⟨_, ha⟩, Subtype.ext ((QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨a⁻¹, ?_⟩)).trans
    (QuotientGroup.out_eq' _))⟩
  simp

/-- *The fibres of the connecting map* are the orbits of $`B^G` acting on the invariant cosets by
left multiplication. -/
theorem connecting_eq_connecting_iff
    {q q' : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)} :
    connecting h hi q = connecting h hi q' ↔
      ∃ t ∈ FixedPoints.subgroup G B,
        t • (q : B ⧸ (i : A →* B).range) = (q' : B ⧸ (i : A →* B).range) := by
  rw [connecting, connecting, mk_connecting_eq_mk_connecting_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  conv_rhs => rw [← QuotientGroup.out_eq' (q : B ⧸ (i : A →* B).range),
    ← QuotientGroup.out_eq' (q' : B ⧸ (i : A →* B).range)]
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, MonoidHom.mem_range,
    MonoidHom.coe_ofClass]
  exact exists_congr fun a ↦ by rw [eq_inv_mul_iff_mul_eq, eq_comm]

/-- *Exactness at $`H^1(G, A)`*: a class is killed in $`H^1(G, B)` exactly when it is in the image
of the connecting map. -/
theorem map_eq_one_iff_mem_range_connecting {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h x = 1 ↔ x ∈ Set.range (connecting h hi) := by
  rw [map_eq_one_iff_exists_connecting h hi]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨_, (mk_mem_invariantCosets_iff _ (NonabelianH1.map_smul h)).mpr fun g ↦ by
      simpa using hb g⟩,
      connecting_eq_mk h hi hb rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, _, rfl⟩

end NonabelianH1

end TauCeti
