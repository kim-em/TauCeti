/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.Topology.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Short exact sequences of discrete modules, and the low-degree connecting maps

A short exact sequence $`0 \to A \to B \to C \to 0` of *discrete* $`G`-modules induces short exact
sequences of _continuous_ cochains

```
0 → Cⁿ(G, A) → Cⁿ(G, B) → Cⁿ(G, C) → 0,
```

and hence connecting homomorphisms $`\delta^0 : H^0(G, C) \to H^1(G, A)` and
$`\delta^1 : H^1(G, C) \to H^2(G, A)` on the explicit low-degree complex of
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree`. This file builds both.

Discreteness of the coefficients is used twice, once at each of the two ends of the sequence.
Discreteness of $`C` gives surjectivity on cochains: a continuous cochain into $`C` is locally
constant, so composing it with _any_ set-theoretic section of $`B \to C` is still continuous
({name}`TauCeti.exists_continuous_lift`). Discreteness of $`B` gives exactness in the middle: every
function out of $`B` is continuous, so the retraction onto the image of
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.incl)}`incl` is continuous, and a
continuous cochain into $`B` that the projection kills retracts to a _continuous_ cochain into $`A`
({forward}`TauCeti.ContCohomology.DiscreteShortExact.exists_continuous_incl_comp_eq`, whence
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.C1_map_incl_eq_inf_ker)}`C1_map_incl_eq_inf_ker`).
Cocycle conditions descend along
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.incl)}`incl` because an injection into a
discrete space reflects continuity; these are the general
{name}`TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1` and
{name (full := TauCeti.ContCohomology.mem_Z2_of_injective_comp_mem_Z2)}`mem_Z2_of_injective_comp_mem_Z2`
of {module}`TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree`. Discreteness of $`A`
and of $`B` is also what makes
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.incl)}`incl` and
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.proj)}`proj` continuous. For general
topological coefficients neither argument applies, since a set-theoretic section need not be
continuous and a continuous cochain need not be locally constant; the cochain sequence can still be
exact when suitable continuous lifts exist. Nothing below is asserted in that more general setting.

The sequence is carried by a structure rather than by loose hypotheses because every statement
here is about the same sequence and has to name the same two coefficient maps.

## Main definitions

* {forward}`TauCeti.ContCohomology.DiscreteShortExact`: a short exact sequence of discrete
  $`G`-modules.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.toShortComplex`: the sequence as a short
  complex of canonical topological coefficient representations.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.restrict`: the same sequence over a subgroup.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.ofAddSubgroup`: the sequence
  $`0 \to N \to B \to B / N \to 0` of a $`G`-stable additive subgroup $`N` of a discrete $`G`-module
  $`B`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.dual`: the dual sequence
  $`0 \to \operatorname{Hom}(C, N) \to \operatorname{Hom}(B, N) \to \operatorname{Hom}(A, N) \to 0`
  of internal homs with the conjugation action, whenever additive homomorphisms $`A \to N` extend
  to $`B`, as they do for a sequence killed by a prime $`p` and for a sequence killed by $`n` when
  $`N` is an injective $`\mathbb{Z}/n\mathbb{Z}`-module; its maps are precomposition with the
  projection and the inclusion, which
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.evalPairing_dual_incl)}`evalPairing_dual_incl`
  and
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.evalPairing_dual_proj)}`evalPairing_dual_proj`
  record as compatibilities of the evaluation pairings.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.inclDistribMulActionHom` and
  {forward}`TauCeti.ContCohomology.DiscreteShortExact.projDistribMulActionHom`: the inclusion and
  projection bundled as equivariant additive homomorphisms, suitable as inputs to
  {forward_lean (ns := TauCeti.ContCohomology.DiscreteShortExact)}`explicitCoeff0`.
  {forward}`TauCeti.ContCohomology.DiscreteShortExact.ofDiscreteModuleMap_inclDistribMulActionHom`
  and
  {forward}`TauCeti.ContCohomology.DiscreteShortExact.ofDiscreteModuleMap_projDistribMulActionHom`
  identify their canonical coefficient maps with those of the raw homomorphisms.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0` and
  {forward}`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1`: the connecting homomorphisms
  $`H^0(G, C) \to H^1(G, A)` and $`H^1(G, C) \to H^2(G, A)`.

## Main statements

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.C1_map_incl_eq_inf_ker` and
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.C1_map_proj_eq_C1)}`C1_map_proj_eq_C1`:
  exactness of $`0 \to C^1(X, A) \to C^1(X, B) \to C^1(X, C) \to 0` at its middle and right nodes,
  with
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.C2_map_incl_eq_inf_ker)}`C2_map_incl_eq_inf_ker`
  and
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.C2_map_proj_eq_C2)}`C2_map_proj_eq_C2`
  the degree-$`2` instances. Exactness at the left node is Mathlib's
  {name}`Function.Injective.comp_left` applied to
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.incl_injective)}`incl_injective`:
  postcomposition with {forward (full := TauCeti.ContCohomology.DiscreteShortExact.incl)}`incl` is
  injective on all cochains $`X \to A`, hence on $`C^1(X, A)` and on $`C^2(G, A)` at
  $`X = G \times G`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_apply` and
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_apply)}`explicitDelta1_apply`:
  the two connecting maps evaluated on representatives, in the shape of Mathlib's discrete
  {name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence")}`groupCohomology.δ₀_apply`
  and
  {name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence")}`groupCohomology.δ₁_apply`.
  They hold for an _arbitrary_ preimage and an arbitrary representing cochain, so they are also the
  public form of the well-definedness of the two maps. The cocycle proofs in their conclusions are
  {name}`TauCeti.ContCohomology.mem_Z1_of_injective_comp_eq_d0` and
  {name (full := TauCeti.ContCohomology.mem_Z2_of_injective_comp_eq_d1)}`mem_Z2_of_injective_comp_eq_d1`
  at the inclusion, which need no cocycle input of their own.

## Implementation notes

Continuity of {forward (full := TauCeti.ContCohomology.DiscreteShortExact.incl)}`incl` and of
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.proj)}`proj` is _not_ carried as data:
$`A` and $`B` are discrete, so every map out of them is continuous. Exactness in the middle is
Mathlib's {name}`Function.Exact`, which is
$`\forall b, \operatorname{proj}(b) = 0 \iff b \in \operatorname{range}(\operatorname{incl})`.

The cochain maps are Mathlib's {name}`AddMonoidHom.compLeft`, postcomposition on a function space;
the statements of exactness are therefore about the image and kernel of that homomorphism restricted
to the cochain subgroup $`C^1 X -`, which is $`C^1(G, -)` at $`X = G` and $`C^2(G, -)` at
$`X = G \times G`. The compatible-pair pullback, which moves the group as well as the coefficients,
is a different map and is not used here.

Both connecting maps are built from a _variable_ preimage first, and the independence of the choice
is a theorem rather than a definitional accident; only then is the map defined by choosing a
preimage with {name}`Function.surjInv`. The cochain-level constructions this passes through are
private, including the retraction used on the kernel of the projection, since they depend on choices
the mathematical statements must not mention; the public interface to them is
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_apply)}`explicitDelta0_apply`
and
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_apply)}`explicitDelta1_apply`,
which hold with whatever preimage a computation has in hand.

The cochain sequences are stated for a topological monoid $`G`. The two connecting maps ask in
addition that the coefficients be discrete $`G`-modules with a _continuous_ action:
{name}`ContinuousSMul` of $`G` on $`A` and {name}`ContinuousSMul` of $`G` on $`B` for $`\delta^0`,
and also {name}`ContinuousSMul` of $`G` on $`C` for $`\delta^1`. Without it $`B^1 \le Z^1` and
$`B^2 \le Z^2` fail and the quotients $`H_1` and $`H_2` cannot be formed. $`\delta^1` asks moreover
for a continuous multiplication on $`G`, which is what carries continuity through $`d^1`.
Restricting the sequence to a subgroup
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.restrict)}`DiscreteShortExact.restrict`)
and the dual sequence
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.dual)}`DiscreteShortExact.dual`, whose
conjugation action needs inverses) ask $`G` to be a group. Profiniteness plays no part here.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.3.2): the long
  exact cohomology sequence of a short exact sequence of discrete $`G`-modules, whose
  degree-$`\le 2` connecting maps are the ones built here.
-/

public section

namespace TauCeti.ContCohomology

universe u vA vB vC vN w

/-! ### Cochain lifting

The canonical set-theoretic lift of a cochain along a surjection, from which the connecting maps
below are built. Its continuity is {name}`TauCeti.exists_continuous_lift`'s argument. -/

section Lift

variable {X : Type w} {B : Type vB} {C : Type vC} {p : B → C}

/-- The canonical lift of a cochain along a surjection: compose it with {name}`Function.surjInv`. -/
private noncomputable def liftCochain (hp : Function.Surjective p) (f : X → C) : X → B :=
  fun x => Function.surjInv hp (f x)

/-- The canonical lift lies over the cochain it lifts. Not a {tactic}`simp` lemma: the head of its
left-hand side is the variable {lean}`p`. -/
private theorem apply_liftCochain (hp : Function.Surjective p) (f : X → C) (x : X) :
    p (liftCochain hp f x) = f x := Function.surjInv_eq hp (f x)

variable [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C] [DiscreteTopology C]

/-- The canonical lift of a continuous cochain is continuous, the target being discrete. -/
private theorem continuous_liftCochain (hp : Function.Surjective p) {f : X → C}
    (hf : Continuous f) : Continuous (liftCochain hp f) :=
  (continuous_of_discreteTopology (f := Function.surjInv hp)).comp hf

end Lift

/-- A short exact sequence $`0 \to A \to B \to C \to 0` of discrete {lean}`G`-modules.

Discreteness of the three modules is what makes the continuous cochain sequences exact:
discreteness of {lean}`C` makes arbitrary set-theoretic lifts of continuous cochains continuous, and
discreteness of {lean}`B` makes the retraction onto the image of the inclusion continuous, which is
what retracts a continuous cochain killed by the projection. Continuity of the two maps is a
further consequence of it, not data. -/
@[ext]
structure DiscreteShortExact (G : Type u) [Monoid G]
    (A : Type vA) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
    (B : Type vB) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    (C : Type vC) [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] where
  /-- The inclusion $`A \to B`. -/
  incl : A →+ B
  /-- The projection $`B \to C`. -/
  proj : B →+ C
  /-- The inclusion is {lean}`G`-equivariant. -/
  incl_equivariant : ∀ (g : G) (a : A), incl (g • a) = g • incl a
  /-- The projection is {lean}`G`-equivariant. -/
  proj_equivariant : ∀ (g : G) (b : B), proj (g • b) = g • proj b
  /-- Exactness on the left. -/
  incl_injective : Function.Injective incl
  /-- Exactness on the right. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness in the middle: $`\operatorname{proj}(b) = 0` exactly when $`b` comes from {lean}`A`.
-/
  exact : Function.Exact incl proj

namespace DiscreteShortExact

section Basic

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The composite $`A \to B \to C` vanishes. -/
@[simp]
theorem proj_incl (a : A) : S.proj (S.incl a) = 0 := S.exact.apply_apply_eq_zero a

/-- The inclusion of a short exact sequence, bundled as an equivariant additive homomorphism. -/
def inclDistribMulActionHom : A →+[G] B where
  toAddMonoidHom := S.incl
  map_smul' := S.incl_equivariant

/-- The projection of a short exact sequence, bundled as an equivariant additive homomorphism. -/
def projDistribMulActionHom : B →+[G] C where
  toAddMonoidHom := S.proj
  map_smul' := S.proj_equivariant

@[simp]
theorem inclDistribMulActionHom_apply (a : A) : S.inclDistribMulActionHom a = S.incl a := (rfl)

@[simp]
theorem projDistribMulActionHom_apply (b : B) : S.projDistribMulActionHom b = S.proj b := (rfl)

/-- The additive homomorphism underlying the bundled inclusion is {name}`incl`. -/
@[simp]
theorem coe_addMonoidHom_inclDistribMulActionHom :
    (S.inclDistribMulActionHom : A →+ B) = S.incl := (rfl)

/-- The additive homomorphism underlying the bundled projection is {name}`proj`. -/
@[simp]
theorem coe_addMonoidHom_projDistribMulActionHom :
    (S.projDistribMulActionHom : B →+ C) = S.proj := (rfl)

/-- The bundled inclusion is injective, as {name}`incl` is. -/
theorem inclDistribMulActionHom_injective : Function.Injective S.inclDistribMulActionHom :=
  S.incl_injective

/-- The bundled projection is surjective, as {name}`proj` is. -/
theorem projDistribMulActionHom_surjective : Function.Surjective S.projDistribMulActionHom :=
  S.proj_surjective

/-- An element of {lean}`B` killed by the projection comes from {lean}`A`. -/
theorem exists_incl_eq {b : B} (hb : S.proj b = 0) : ∃ a : A, S.incl a = b := S.exact b |>.1 hb

include S in
/-- A natural number killing the middle term of a short exact sequence kills its sub-object. -/
theorem nsmul_eq_zero_left {n : ℕ} (hB : ∀ b : B, n • b = 0) (a : A) : n • a = 0 :=
  S.incl_injective (by rw [map_nsmul, hB, map_zero])

include S in
/-- A natural number killing the middle term of a short exact sequence kills its quotient. -/
theorem nsmul_eq_zero_right {n : ℕ} (hB : ∀ b : B, n • b = 0) (c : C) : n • c = 0 := by
  obtain ⟨b, rfl⟩ := S.proj_surjective c
  rw [← map_nsmul, hB, map_zero]

end Basic

section CanonicalCoefficientMaps

variable {G : Type u} [Monoid G]
  {B : Type w} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]

section Incl

variable
  {A : Type w} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The canonical coefficient map of the bundled inclusion is that of the raw inclusion: the
explicit comparison lemmas are stated for {lean}`S.inclDistribMulActionHom`, the canonical long
exact sequence for {lean}`S.incl`. -/
theorem ofDiscreteModuleMap_inclDistribMulActionHom :
    ofDiscreteModuleMap S.inclDistribMulActionHom.toAddMonoidHom.toIntLinearMap
        (fun g a ↦ map_smul S.inclDistribMulActionHom g a) =
      ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant := (rfl)

end Incl

section Proj

variable
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {C : Type w} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The canonical coefficient map of the bundled projection is that of the raw projection: the
explicit comparison lemmas are stated for {lean}`S.projDistribMulActionHom`, the canonical long
exact sequence for {lean}`S.proj`. -/
theorem ofDiscreteModuleMap_projDistribMulActionHom :
    ofDiscreteModuleMap S.projDistribMulActionHom.toAddMonoidHom.toIntLinearMap
        (fun g b ↦ map_smul S.projDistribMulActionHom g b) =
      ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant := (rfl)

end Proj

end CanonicalCoefficientMaps

section OfAddSubgroup

variable {G : Type u} [Monoid G]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]

/-- The short exact sequence $`0 \to N \to B \to B / N \to 0` of a {lean}`G`-stable additive
subgroup {lean}`N` of a discrete {lean}`G`-module {lean}`B`. The subgroup carries the subspace
topology and the restricted action {name}`AddSubgroup.restrictDistribMulAction`; the quotient
carries the quotient topology, which is discrete, and the quotient action
{name}`AddSubgroup.quotientDistribMulAction`. -/
def ofAddSubgroup (N : AddSubgroup B) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N) :
    letI := N.restrictDistribMulAction hN
    letI := N.quotientDistribMulAction hN
    DiscreteShortExact G N B (B ⧸ N) :=
  letI := N.restrictDistribMulAction hN
  letI := N.quotientDistribMulAction hN
  { incl := N.subtype
    proj := QuotientAddGroup.mk' N
    incl_equivariant := N.restrictDistribMulAction_coe_smul hN
    proj_equivariant := fun g b ↦ (N.quotientDistribMulAction_smul_mk hN g b).symm
    incl_injective := N.subtype_injective
    proj_surjective := QuotientAddGroup.mk'_surjective N
    exact := by
      rw [AddMonoidHom.exact_iff, QuotientAddGroup.ker_mk', AddSubgroup.range_subtype] }

@[simp]
theorem ofAddSubgroup_incl (N : AddSubgroup B) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N) :
    letI := N.restrictDistribMulAction hN
    letI := N.quotientDistribMulAction hN
    (ofAddSubgroup N hN).incl = N.subtype :=
  (rfl)

@[simp]
theorem ofAddSubgroup_proj (N : AddSubgroup B) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N) :
    letI := N.restrictDistribMulAction hN
    letI := N.quotientDistribMulAction hN
    (ofAddSubgroup N hN).proj = QuotientAddGroup.mk' N :=
  (rfl)

end OfAddSubgroup

section Restrict

variable {G : Type u} [Group G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- A short exact sequence of discrete {lean}`G`-modules restricts to one of discrete
{lean}`T`-modules, for any subgroup $`T \le G`. The two maps are unchanged; the naturality of the
connecting maps under restriction is stated against this sequence. -/
def restrict (T : Subgroup G) : DiscreteShortExact T A B C where
  incl := S.incl
  proj := S.proj
  incl_equivariant t a := S.incl_equivariant (t : G) a
  proj_equivariant t b := S.proj_equivariant (t : G) b
  incl_injective := S.incl_injective
  proj_surjective := S.proj_surjective
  exact := S.exact

@[simp]
theorem restrict_incl (T : Subgroup G) : (S.restrict T).incl = S.incl := (rfl)

@[simp]
theorem restrict_proj (T : Subgroup G) : (S.restrict T).proj = S.proj := (rfl)

end Restrict

section Dual

variable {G : Type u} [Group G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)
  (N : Type vN) [AddCommGroup N] [DistribMulAction G N]

/-- *The dual short exact sequence.* For a short exact sequence $`0 \to A \to B \to C \to 0` of
discrete {lean}`G`-modules and a {lean}`G`-module {lean}`N` such that every homomorphism
{lean}`A →+ N` extends to {lean}`B`, that is, precomposition with the inclusion is surjective on
internal homs, precomposition with the two maps gives the short exact sequence

$$`0 \to \operatorname{InternalHom}(G, C, N) \to \operatorname{InternalHom}(G, B, N) \to \operatorname{InternalHom}(G, A, N) \to 0`

of internal homs with their conjugation actions. The extension hypothesis is the only input beyond
the exactness of {lean}`S`: injectivity on the left is {name}`InternalHom.precomp_injective` and
exactness in the middle is {name}`InternalHom.exact_precomp`, for every {lean}`N`. It holds for
every {lean}`N` when {lean}`B` is killed by a prime $`p`, since {lean}`A` embeds in {lean}`B` and
$`\operatorname{Hom}(-, N)` is exact on $`\mathbb{F}_p`-vector spaces
({name}`InternalHom.precomp_surjective` applied to {name}`inclDistribMulActionHom_injective`), and
it holds when {lean}`B` is killed by $`n` and {lean}`N` satisfies Baer's criterion over
$`\mathbb{Z}/n\mathbb{Z}`, for instance $`N = \mathbb{Z}/n\mathbb{Z}` with any action when
$`n \ne 0` ({name}`InternalHom.precomp_surjective_of_baer`, stated for the inclusion of {lean}`S` as
{forward}`precomp_inclDistribMulActionHom_surjective_of_baer`). Evaluation identifies the two maps:
{forward}`evalPairing_dual_incl` and {forward}`evalPairing_dual_proj`. -/
def dual (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N))) :
    DiscreteShortExact G (InternalHom G C N) (InternalHom G B N) (InternalHom G A N) where
  incl := (InternalHom.precomp G S.projDistribMulActionHom).toAddMonoidHom
  proj := (InternalHom.precomp G S.inclDistribMulActionHom).toAddMonoidHom
  incl_equivariant g φ := map_smul (InternalHom.precomp G S.projDistribMulActionHom) g φ
  proj_equivariant g φ := map_smul (InternalHom.precomp G S.inclDistribMulActionHom) g φ
  incl_injective := InternalHom.precomp_injective S.proj_surjective
  proj_surjective := hsurj
  exact := InternalHom.exact_precomp S.inclDistribMulActionHom S.projDistribMulActionHom
    S.proj_surjective S.exact

/-- *The extension hypothesis of {name}`dual` for a sequence killed by {lean}`n` and a Baer target.*
If {lean}`B` is killed by {lean}`n` and {lean}`N` satisfies Baer's criterion over
$`\mathbb{Z}/n\mathbb{Z}`, precomposition with the inclusion of {lean}`S` is surjective on internal
homs into {lean}`N`. -/
theorem precomp_inclDistribMulActionHom_surjective_of_baer {n : ℕ} [Module (ZMod n) N]
    (hN : Module.Baer (ZMod n) N) (hB : ∀ b : B, n • b = 0) :
    Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N)) :=
  InternalHom.precomp_surjective_of_baer hN hB S.inclDistribMulActionHom_injective

variable (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N)))

@[simp]
theorem dual_incl : (S.dual N hsurj).incl =
    (InternalHom.precomp G S.projDistribMulActionHom (N := N)).toAddMonoidHom :=
  (rfl)

@[simp]
theorem dual_proj : (S.dual N hsurj).proj =
    (InternalHom.precomp G S.inclDistribMulActionHom (N := N)).toAddMonoidHom :=
  (rfl)

/-- The inclusion of the dual sequence is precomposition with the projection: the evaluation
pairings of {lean}`InternalHom G C N` with {lean}`C` and of {lean}`InternalHom G B N` with {lean}`B`
are compatible along the two maps. -/
theorem evalPairing_dual_incl (φ : InternalHom G C N) (b : B) :
    InternalHom.evalPairing G ((S.dual N hsurj).incl φ) b =
      InternalHom.evalPairing G φ (S.proj b) := by
  rw [dual_incl]
  exact InternalHom.evalPairing_precomp S.projDistribMulActionHom φ b

/-- The projection of the dual sequence is precomposition with the inclusion: the evaluation
pairings of {lean}`InternalHom G B N` with {lean}`B` and of {lean}`InternalHom G A N` with {lean}`A`
are compatible along the two maps. -/
theorem evalPairing_dual_proj (ψ : InternalHom G B N) (a : A) :
    InternalHom.evalPairing G ((S.dual N hsurj).proj ψ) a =
      InternalHom.evalPairing G ψ (S.incl a) := by
  rw [dual_proj]
  exact InternalHom.evalPairing_precomp S.inclDistribMulActionHom ψ a

/-- The equivariant inclusion of the dual sequence is precomposition with the equivariant projection
of the original sequence. -/
@[simp]
theorem dual_inclDistribMulActionHom :
    (S.dual N hsurj).inclDistribMulActionHom = InternalHom.precomp G S.projDistribMulActionHom :=
  DistribMulActionHom.ext fun _ => rfl

/-- The equivariant projection of the dual sequence is precomposition with the equivariant inclusion
of the original sequence. -/
@[simp]
theorem dual_projDistribMulActionHom :
    (S.dual N hsurj).projDistribMulActionHom = InternalHom.precomp G S.inclDistribMulActionHom :=
  DistribMulActionHom.ext fun _ => rfl

end Dual

section Retract

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The retraction of the inclusion onto its image. It is a left inverse of {lean}`S.incl`
everywhere ({forward}`TauCeti.ContCohomology.DiscreteShortExact.retract_incl`) and a right inverse
of it on the kernel of {lean}`S.proj`
({forward}`TauCeti.ContCohomology.DiscreteShortExact.incl_retract`), which is the only place its
value is used: it is what turns a cochain into {lean}`B` killed by the projection into a cochain
into {lean}`A`. -/
private noncomputable def retract : B → A := Function.invFun S.incl

@[simp]
private theorem retract_incl (a : A) : S.retract (S.incl a) = a :=
  Function.leftInverse_invFun S.incl_injective a

/-- On the kernel of the projection the retraction is a genuine section of the inclusion. -/
private theorem incl_retract {b : B} (hb : S.proj b = 0) : S.incl (S.retract b) = b :=
  Function.invFun_eq (S.exists_incl_eq hb)

@[simp]
private theorem retract_zero : S.retract (0 : B) = 0 := by
  simpa using S.retract_incl 0

end Retract

section Cochains

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C) {X : Type w}

variable [TopologicalSpace X]

/-- A continuous cochain into {lean}`B` killed by the projection comes from a continuous cochain
into {lean}`A`, obtained by retracting the cochain pointwise. -/
theorem exists_continuous_incl_comp_eq {φ : X → B} (hφ : Continuous φ)
    (hzero : ∀ x, S.proj (φ x) = 0) : ∃ a : X → A, Continuous a ∧ ∀ x, S.incl (a x) = φ x :=
  ⟨fun x => S.retract (φ x), (continuous_of_discreteTopology (f := S.retract)).comp hφ,
    fun x => S.incl_retract (hzero x)⟩

variable (X) in
/-- Exactness of $`0 \to C^1(X, A) \to C^1(X, B) \to C^1(X, C) \to 0` at the middle node: a
continuous cochain into {lean}`B` is killed by the projection exactly when it is the image of a
continuous cochain into {lean}`A`. Taking $`X = G` this is degree $`1`, and taking $`X = G \times G`
it is degree $`2`. -/
theorem C1_map_incl_eq_inf_ker :
    AddSubgroup.map (S.incl.compLeft X) (C1 X A) = C1 X B ⊓ (S.proj.compLeft X).ker := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact AddSubgroup.mem_inf.2 ⟨mem_C1_iff.2
      ((continuous_of_discreteTopology (f := S.incl)).comp (mem_C1_iff.1 ha)),
      AddMonoidHom.mem_ker.2 (funext fun x => S.proj_incl (a x))⟩
  · intro hf
    obtain ⟨hcont, hker⟩ := AddSubgroup.mem_inf.1 hf
    obtain ⟨a, ha, hincl⟩ := S.exists_continuous_incl_comp_eq (mem_C1_iff.1 hcont)
      fun x => congrFun (AddMonoidHom.mem_ker.1 hker) x
    exact ⟨a, mem_C1_iff.2 ha, funext hincl⟩

variable (X) in
/-- Exactness of $`C^1(X, B) \to C^1(X, C) \to 0` at the right node: every continuous cochain into
{lean}`C` lifts, by {name}`TauCeti.exists_continuous_lift`. -/
theorem C1_map_proj_eq_C1 : AddSubgroup.map (S.proj.compLeft X) (C1 X B) = C1 X C := by
  ext f
  refine ⟨?_, fun hf => ?_⟩
  · rintro ⟨e, he, rfl⟩
    exact mem_C1_iff.2
      ((continuous_of_discreteTopology (f := S.proj)).comp (mem_C1_iff.1 he))
  · obtain ⟨e, he, hef⟩ := exists_continuous_lift S.proj_surjective (mem_C1_iff.1 hf)
    exact ⟨e, mem_C1_iff.2 he, funext hef⟩

end Cochains

section LowDegreeCochains

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- Exactness of $`0 \to C^2(G, A) \to C^2(G, B) \to C^2(G, C) \to 0` in the middle: the degree-$`2`
instance of {name}`TauCeti.ContCohomology.DiscreteShortExact.C1_map_incl_eq_inf_ker`, at
$`X = G \times G`. -/
theorem C2_map_incl_eq_inf_ker :
    AddSubgroup.map (S.incl.compLeft (G × G)) (C2 G A) =
      C2 G B ⊓ (S.proj.compLeft (G × G)).ker := by
  simp only [C2_eq_C1]
  exact S.C1_map_incl_eq_inf_ker (G × G)

/-- Exactness of $`0 \to C^2(G, A) \to C^2(G, B) \to C^2(G, C) \to 0` on the right: the degree-$`2`
instance of {name}`TauCeti.ContCohomology.DiscreteShortExact.C1_map_proj_eq_C1`, at
$`X = G \times G`. -/
theorem C2_map_proj_eq_C2 : AddSubgroup.map (S.proj.compLeft (G × G)) (C2 G B) = C2 G C := by
  simp only [C2_eq_C1]
  exact S.C1_map_proj_eq_C1 (G × G)

end LowDegreeCochains

section Delta0Cochain

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The $`1`-cochain attached to an element $`b : B` whose image in {lean}`C` is invariant: the
retraction of $`d^0 b`, which is killed by the projection exactly because that image is invariant.
-/
private noncomputable def delta0Cochain (b : B) : G → A := fun g => S.retract (d0 G B b g)

/-- The value of the cochain representing $`\delta^0` at a chosen preimage. -/
@[simp]
private theorem delta0Cochain_apply (b : B) (g : G) :
    S.delta0Cochain b g = S.retract (d0 G B b g) := (rfl)

variable {S}

/-- If the image of {lean}`b` in {lean}`C` is {lean}`G`-invariant then its coboundary $`d^0 b` is
killed by the projection, hence — the sequence being exact in the middle — comes from {lean}`A`. -/
theorem proj_d0_eq_zero {b : B} (hb : S.proj b ∈ H0 G C) (g : G) : S.proj (d0 G B b g) = 0 := by
  rw [map_d0_apply S.proj S.proj_equivariant, d0_apply,
    (FixedPoints.mem_addSubgroup G C (S.proj b)).1 hb g, sub_self]

/-- The image in {lean}`B` of the cochain representing $`\delta^0` is $`d^0 b`. -/
private theorem incl_delta0Cochain {b : B} (hb : S.proj b ∈ H0 G C) (g : G) :
    S.incl (S.delta0Cochain b g) = g • b - b := by
  rw [S.delta0Cochain_apply, S.incl_retract (proj_d0_eq_zero hb g), d0_apply]

/-- The sum of two elements with invariant image again has invariant image. -/
private theorem proj_add_mem_H0 {b b' : B} (hb : S.proj b ∈ H0 G C) (hb' : S.proj b' ∈ H0 G C) :
    S.proj (b + b') ∈ H0 G C := by
  rw [map_add]
  exact add_mem hb hb'

/-- The cochain of a sum of preimages is the sum of their cochains. -/
private theorem delta0Cochain_add {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) :
    S.delta0Cochain (b + b') = S.delta0Cochain b + S.delta0Cochain b' := by
  refine funext fun g => S.incl_injective ?_
  rw [incl_delta0Cochain (proj_add_mem_H0 hb hb'), Pi.add_apply, map_add,
    incl_delta0Cochain hb, incl_delta0Cochain hb', smul_add]
  abel

variable (S) in
/-- The chosen preimage of an invariant of {lean}`C` has invariant image, tautologically. -/
private theorem proj_surjInv_mem_H0 (c : H0 G C) :
    S.proj (Function.surjInv S.proj_surjective (c : C)) ∈ H0 G C := by
  rw [Function.surjInv_eq S.proj_surjective]
  exact c.property

end Delta0Cochain

section Delta0

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The cochain attached to a preimage of an invariant is a continuous $`1`-cocycle. -/
private theorem delta0Cochain_mem_Z1 {b : B} (hb : S.proj b ∈ H0 G C) :
    S.delta0Cochain b ∈ Z1 G A :=
  mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant (incl_delta0Cochain hb)

variable [ContinuousSMul G A]

variable (S) in
/-- The class in $`H^1(G, A)` of the cochain attached to a chosen preimage. The public connecting
map is this class at the preimage {lean}`Function.surjInv S.proj_surjective`; the choice does not
matter by {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta0Class_congr`. -/
private noncomputable def delta0Class (b : B) (hb : S.proj b ∈ H0 G C) : H1 G A :=
  H1pi G A ⟨S.delta0Cochain b, delta0Cochain_mem_Z1 hb⟩

/-- The class attached to a preimage is represented by its $`\delta^0` cochain. -/
@[simp]
private theorem delta0Class_def (b : B) (hb : S.proj b ∈ H0 G C) :
    S.delta0Class b hb = H1pi G A ⟨S.delta0Cochain b, delta0Cochain_mem_Z1 hb⟩ := (rfl)

/-- Two preimages of the same invariant of {lean}`C` give the same class: their difference comes
from {lean}`A`, and the two cochains differ by its coboundary. -/
private theorem delta0Class_congr {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) (h : S.proj b = S.proj b') :
    S.delta0Class b hb = S.delta0Class b' hb' := by
  obtain ⟨a₀, ha₀⟩ := S.exists_incl_eq (b := b' - b) (by rw [map_sub, h, sub_self])
  refine H1pi_eq_iff.2 (mem_B1_iff.2 ⟨-a₀, fun g => S.incl_injective ?_⟩)
  have h₁ : S.incl (S.delta0Cochain b g) = g • b - b := incl_delta0Cochain hb g
  have h₂ : S.incl (S.delta0Cochain b' g) = g • b' - b' := incl_delta0Cochain hb' g
  simp only [Pi.sub_apply]
  rw [map_sub, S.incl_equivariant, map_neg, ha₀, map_sub, h₁, h₂, smul_neg, smul_sub]
  abel

/-- The class attached to a sum of preimages is the sum of the classes. -/
private theorem delta0Class_add {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) :
    S.delta0Class (b + b') (proj_add_mem_H0 hb hb') =
      S.delta0Class b hb + S.delta0Class b' hb' := by
  rw [delta0Class_def, delta0Class_def, delta0Class_def, ← map_add]
  exact congrArg (H1pi G A) (Subtype.ext (delta0Cochain_add hb hb'))

variable (S)

/-- *The connecting homomorphism $`\delta^0 : H^0(G, C) \to H^1(G, A)`.* Choose a preimage in
{lean}`B` of an invariant of {lean}`C` and take the class of the retraction of its coboundary. -/
noncomputable def explicitDelta0 : H0 G C →+ H1 G A :=
  AddMonoidHom.mk' (fun c => S.delta0Class _ (S.proj_surjInv_mem_H0 c)) fun c c' => by
    rw [← delta0Class_add (S.proj_surjInv_mem_H0 c) (S.proj_surjInv_mem_H0 c')]
    exact delta0Class_congr _ (proj_add_mem_H0 (S.proj_surjInv_mem_H0 c)
      (S.proj_surjInv_mem_H0 c')) (by
      rw [Function.surjInv_eq S.proj_surjective, map_add, Function.surjInv_eq S.proj_surjective,
        Function.surjInv_eq S.proj_surjective, AddSubgroup.coe_add])

/-- *$`\delta^0` on representatives.* For _any_ preimage {lean}`b` of an invariant {lean}`c` and any
$`a : G \to A` with $`\operatorname{incl} \circ a = d^0 b`, {lean}`a` is a continuous $`1`-cocycle
({name}`TauCeti.ContCohomology.mem_Z1_of_injective_comp_eq_d0` at the inclusion) and its class is
$`\delta^0 c`. This mirrors the shape of Mathlib's discrete
{name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence")}`groupCohomology.δ₀_apply`.
-/
theorem explicitDelta0_apply (c : H0 G C) {b : B} (hb : S.proj b = (c : C)) {a : G → A}
    (hab : ∀ g : G, S.incl (a g) = g • b - b) :
    S.explicitDelta0 c =
      H1pi G A ⟨a, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hab⟩ := by
  have hbinv : S.proj b ∈ H0 G C := by
    rw [hb]
    exact c.property
  have hcochain : a = S.delta0Cochain b :=
    funext fun g => S.incl_injective (by rw [hab, incl_delta0Cochain hbinv])
  rw [explicitDelta0, AddMonoidHom.mk'_apply,
    delta0Class_congr (S.proj_surjInv_mem_H0 c) hbinv
      (by rw [Function.surjInv_eq S.proj_surjective, hb]), delta0Class_def]
  exact congrArg (H1pi G A) (Subtype.ext hcochain.symm)

end Delta0

section Delta1Cochain

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The $`2`-cochain attached to a lift $`e : G \to B` of a $`1`-cocycle on {lean}`C`: the
retraction of $`d^1 e`, which is killed by the projection exactly because the cocycle is one. -/
private noncomputable def delta1Cochain (e : G → B) : G × G → A := fun p => S.retract (d1 G B e p)

/-- The value of the cochain representing $`\delta^1` at a chosen lift. -/
@[simp]
private theorem delta1Cochain_apply (e : G → B) (p : G × G) :
    S.delta1Cochain e p = S.retract (d1 G B e p) := (rfl)

variable {S}

/-- If {lean}`e` lies over a $`1`-cocycle {lean}`f` on {lean}`C` then its coboundary $`d^1 e` is
killed by the projection, hence — the sequence being exact in the middle — comes from {lean}`A`. -/
theorem proj_d1_eq_zero {e : G → B} {f : G → C} (he : ∀ g, S.proj (e g) = f g)
    (hf : groupCohomology.IsCocycle₁ f) (p : G × G) : S.proj (d1 G B e p) = 0 := by
  obtain ⟨g, h⟩ := p
  rw [map_d1_apply S.proj S.proj_equivariant]
  simp only [he]
  exact congrFun (d1_apply_eq_zero_iff.2 hf) (g, h)

/-- The image in {lean}`B` of the cochain representing $`\delta^1` is $`d^1 e`. -/
private theorem incl_delta1Cochain {e : G → B} {f : G → C} (he : ∀ g, S.proj (e g) = f g)
    (hf : groupCohomology.IsCocycle₁ f) (p : G × G) :
    S.incl (S.delta1Cochain e p) = d1 G B e p := by
  rw [S.delta1Cochain_apply, S.incl_retract (proj_d1_eq_zero he hf p)]

/-- The sum of two lifts of $`1`-cocycles again lies over a $`1`-cocycle. -/
private theorem isCocycle₁_proj_add {e e' : G → B}
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g))
    (hf' : groupCohomology.IsCocycle₁ fun g => S.proj (e' g)) :
    groupCohomology.IsCocycle₁ fun g => S.proj ((e + e') g) := by
  intro g h
  simp only [Pi.add_apply, map_add, hf g h, hf' g h, smul_add]
  abel

end Delta1Cochain

section Delta1Lift

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The canonical lift of a continuous $`1`-cocycle on {lean}`C` is continuous. -/
private theorem continuous_liftCochain_coe (f : Z1 G C) :
    Continuous (liftCochain S.proj_surjective (f : G → C)) :=
  continuous_liftCochain S.proj_surjective (mem_Z1_iff.1 f.property).1

/-- The projection of the canonical lift of a continuous $`1`-cocycle on {lean}`C` is a
$`1`-cocycle: by {name}`apply_liftCochain` it is the cocycle itself. -/
private theorem isCocycle₁_proj_liftCochain (f : Z1 G C) :
    groupCohomology.IsCocycle₁ fun g =>
      S.proj (liftCochain S.proj_surjective (f : G → C) g) := by
  simpa only [apply_liftCochain S.proj_surjective] using (mem_Z1_iff.1 f.property).2

end Delta1Lift

section Delta1

variable {G : Type u} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The cochain attached to a lift of a continuous $`1`-cocycle is a continuous $`2`-cocycle. -/
private theorem delta1Cochain_mem_Z2 {e : G → B} (hc : Continuous e) {f : G → C}
    (he : ∀ g, S.proj (e g) = f g) (hf : groupCohomology.IsCocycle₁ f) :
    S.delta1Cochain e ∈ Z2 G A :=
  mem_Z2_of_injective_comp_eq_d1 S.incl_injective S.incl_equivariant hc fun g h => by
    rw [incl_delta1Cochain he hf, d1_apply]

variable [ContinuousSMul G A]

variable (S) in
/-- The class in $`H^2(G, A)` of the cochain attached to a chosen continuous lift of a continuous
$`1`-cocycle on {lean}`C`. The choice of lift does not matter, by
{forward}`TauCeti.ContCohomology.DiscreteShortExact.delta1Class_congr`. -/
private noncomputable def delta1Class {e : G → B} (hc : Continuous e)
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g)) : H2 G A :=
  H2pi G A ⟨S.delta1Cochain e, delta1Cochain_mem_Z2 hc (fun _ => rfl) hf⟩

/-- The class attached to a lift is represented by its $`\delta^1` cochain. -/
private theorem delta1Class_def {e : G → B} (hc : Continuous e)
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g)) :
    S.delta1Class hc hf =
      H2pi G A ⟨S.delta1Cochain e, delta1Cochain_mem_Z2 hc (fun _ => rfl) hf⟩ := (rfl)

/-- Two continuous lifts of the same continuous $`1`-cocycle give the same class: their difference
is the image of a continuous $`1`-cochain on {lean}`A`, and the two $`2`-cochains differ by its
coboundary. -/
private theorem delta1Class_congr {e e' : G → B} (hc : Continuous e) (hc' : Continuous e')
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g))
    (hf' : groupCohomology.IsCocycle₁ fun g => S.proj (e' g))
    (hproj : (fun g => S.proj (e g)) = fun g => S.proj (e' g)) :
    S.delta1Class hc hf = S.delta1Class hc' hf' := by
  have hzero : ∀ g : G, S.proj (e' g - e g) = 0 := fun g => by
    rw [map_sub, ← congrFun hproj g, sub_self]
  obtain ⟨u, hu, hincl⟩ :=
    S.exists_continuous_incl_comp_eq (hc'.sub hc) hzero
  have hne : (fun x => S.incl ((-u) x)) = e - e' := by
    funext x
    simp only [Pi.neg_apply, map_neg, hincl, Pi.sub_apply]
    abel
  refine H2pi_eq_iff.2 (mem_B2_iff.2 ⟨-u, hu.neg, funext fun p => ?_⟩)
  obtain ⟨g, h⟩ := p
  refine S.incl_injective ?_
  rw [Pi.sub_apply, map_sub S.incl, incl_delta1Cochain (fun _ => rfl) hf,
    incl_delta1Cochain (fun _ => rfl) hf', map_d1_apply S.incl S.incl_equivariant, hne,
    map_sub (d1 G B), Pi.sub_apply]

/-- The class attached to a sum of lifts is the sum of the classes. -/
private theorem delta1Class_add {e e' : G → B} (hc : Continuous e) (hc' : Continuous e')
    (hf : groupCohomology.IsCocycle₁ fun g => S.proj (e g))
    (hf' : groupCohomology.IsCocycle₁ fun g => S.proj (e' g)) :
    S.delta1Class (hc.add hc') (isCocycle₁_proj_add hf hf') =
      S.delta1Class hc hf + S.delta1Class hc' hf' := by
  rw [delta1Class_def (hc.add hc') (isCocycle₁_proj_add hf hf'), delta1Class_def hc hf,
    delta1Class_def hc' hf', ← map_add]
  refine congrArg (H2pi G A) (Subtype.ext (funext fun p => S.incl_injective ?_))
  rw [incl_delta1Cochain (fun _ => rfl) (isCocycle₁_proj_add hf hf'), AddSubgroup.coe_add,
    Pi.add_apply, map_add S.incl, incl_delta1Cochain (fun _ => rfl) hf,
    incl_delta1Cochain (fun _ => rfl) hf']
  exact congrFun (map_add (d1 G B) e e') p

variable (S) in
/-- $`\delta^1` before descending to cohomology: the class in $`H^2(G, A)` attached to a continuous
$`1`-cocycle on {lean}`C`, through its canonical lift. -/
private noncomputable def delta1Hom : Z1 G C →+ H2 G A :=
  AddMonoidHom.mk'
    (fun f => S.delta1Class (S.continuous_liftCochain_coe f) (S.isCocycle₁_proj_liftCochain f))
    fun f f' => by
      refine (delta1Class_congr _ ((S.continuous_liftCochain_coe f).add
        (S.continuous_liftCochain_coe f')) (S.isCocycle₁_proj_liftCochain (f + f'))
        (isCocycle₁_proj_add (S.isCocycle₁_proj_liftCochain f) (S.isCocycle₁_proj_liftCochain f'))
        (funext fun g => by
          rw [apply_liftCochain S.proj_surjective, Pi.add_apply, map_add,
            apply_liftCochain S.proj_surjective, apply_liftCochain S.proj_surjective,
            AddSubgroup.coe_add, Pi.add_apply])).trans ?_
      exact delta1Class_add _ _ (S.isCocycle₁_proj_liftCochain f) (S.isCocycle₁_proj_liftCochain f')

/-- Before descent to $`H^1`, $`\delta^1` is the class of the cochain obtained from the canonical
lift. -/
private theorem delta1Hom_apply (f : Z1 G C) :
    S.delta1Hom f =
      S.delta1Class (S.continuous_liftCochain_coe f) (S.isCocycle₁_proj_liftCochain f) := (rfl)

/-- Before descent to $`H^1`, $`\delta^1` is the class of the cochain of _any_ continuous lift. -/
private theorem delta1Hom_eq_of_lift (f : Z1 G C) {e : G → B} (hc : Continuous e)
    (he : ∀ g, S.proj (e g) = (f : G → C) g) :
    S.delta1Hom f =
      H2pi G A ⟨S.delta1Cochain e, delta1Cochain_mem_Z2 hc he (mem_Z1_iff.1 f.property).2⟩ := by
  have he' : groupCohomology.IsCocycle₁ fun g => S.proj (e g) := by
    simpa only [he] using (mem_Z1_iff.1 f.property).2
  have hproj : (fun g => S.proj (liftCochain S.proj_surjective (f : G → C) g)) =
      fun g => S.proj (e g) := funext fun g => by
    rw [apply_liftCochain S.proj_surjective, he]
  rw [delta1Hom_apply, delta1Class_congr _ hc (S.isCocycle₁_proj_liftCochain f) he' hproj,
    delta1Class_def]

/-- $`\delta^1` before descent to cohomology kills the $`1`-coboundaries. -/
private theorem delta1Hom_eq_zero_of_mem_B1 (f : Z1 G C) (hf : (f : G → C) ∈ B1 G C) :
    S.delta1Hom f = 0 := by
  obtain ⟨c, hc⟩ := mem_B1_iff.1 hf
  obtain ⟨b, hpb⟩ := S.proj_surjective c
  have he : ∀ g : G, S.proj (d0 G B b g) = (f : G → C) g := fun g => by
    rw [map_d0_apply S.proj S.proj_equivariant, hpb, d0_apply, hc g]
  have hzero : S.delta1Cochain (d0 G B b) = 0 := funext fun p => by
    rw [delta1Cochain_apply, congrFun (d1_comp_d0_apply (G := G) b) p]
    exact S.retract_zero
  rw [delta1Hom_eq_of_lift f (continuous_d0_apply (G := G) b) he]
  exact (congrArg (H2pi G A) (Subtype.ext hzero)).trans (map_zero _)

variable [ContinuousSMul G C]

variable (S) in
/-- *The connecting homomorphism $`\delta^1 : H^1(G, C) \to H^2(G, A)`.* Lift a continuous
$`1`-cocycle on {lean}`C` to a continuous $`1`-cochain on {lean}`B` and take the class of the
retraction of its $`d^1`. -/
noncomputable def explicitDelta1 : H1 G C →+ H2 G A :=
  QuotientAddGroup.lift ((B1 G C).addSubgroupOf (Z1 G C)) S.delta1Hom fun f hf =>
    S.delta1Hom_eq_zero_of_mem_B1 f (AddSubgroup.mem_addSubgroupOf.1 hf)

/-- The quotient lift defining {name}`explicitDelta1` computes to {name}`delta1Hom` on a
representative. -/
private theorem explicitDelta1_H1pi (f : Z1 G C) :
    S.explicitDelta1 (H1pi G C f) = S.delta1Hom f := by
  rw [explicitDelta1]
  exact QuotientAddGroup.lift_mk' _ _ f

variable (S) in
/-- *$`\delta^1` on representatives.* For _any_ continuous lift {lean}`e` of a continuous
$`1`-cocycle {lean}`f` on {lean}`C` and any $`a : G \times G \to A` with
$`\operatorname{incl} \circ a = d^1 e`, {lean}`a` is a continuous $`2`-cocycle
({name}`TauCeti.ContCohomology.mem_Z2_of_injective_comp_eq_d1` at the inclusion) and its class is
$`\delta^1` of the class of {lean}`f`. This mirrors the shape of Mathlib's discrete
{name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence")}`groupCohomology.δ₁_apply`.
-/
theorem explicitDelta1_apply (f : Z1 G C) {e : G → B} (hc : Continuous e)
    (he : ∀ g, S.proj (e g) = (f : G → C) g) {a : G × G → A}
    (hae : ∀ g h : G, S.incl (a (g, h)) = g • e h - e (g * h) + e g) :
    S.explicitDelta1 (H1pi G C f) = H2pi G A
      ⟨a, mem_Z2_of_injective_comp_eq_d1 S.incl_injective S.incl_equivariant hc hae⟩ := by
  have hcochain : a = S.delta1Cochain e := funext fun p => by
    obtain ⟨g, h⟩ := p
    exact S.incl_injective (((hae g h).trans (d1_apply e g h).symm).trans
      (incl_delta1Cochain he (mem_Z1_iff.1 f.property).2 (g, h)).symm)
  rw [explicitDelta1_H1pi, delta1Hom_eq_of_lift f hc he]
  exact congrArg (H2pi G A) (Subtype.ext hcochain.symm)

end Delta1

end DiscreteShortExact

end TauCeti.ContCohomology

namespace TauCeti.ContCohomology.DiscreteShortExact

universe uS

open CategoryTheory

variable {G : Type*} [Monoid G]
  {A : Type uS} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type uS} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type uS} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

-- Exposed because the generated `@[simps]` field lemmas are `rfl` proofs about this body.
/-- A short exact sequence of discrete {lean}`G`-modules as a short complex of canonical coefficient
objects in {lean}`TopRep ℤ G`. -/
@[expose, simps]
def toShortComplex : ShortComplex (TopRep.{uS} ℤ G) where
  f := ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant
  g := ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant
  zero := TopRep.hom_ext <| DFunLike.ext _ _ fun a : A ↦ S.proj_incl a

-- A pre-lemma (`simp↓`): otherwise the `@[simps]` lemma `toShortComplex_g` rewrites
-- `S.toShortComplex.g` first, and `ofDiscreteModuleMap_hom_apply` does not match the result, whose
-- implicit objects `S.toShortComplex.X₂` and `S.toShortComplex.X₃` are not reducibly
-- `ofDiscreteModule ℤ G B` and `ofDiscreteModule ℤ G C`.
/-- The projection of the coefficient short complex is the given projection on elements. -/
@[simp↓] theorem toShortComplex_g_hom_apply (b : B) :
    S.toShortComplex.g.hom b = S.proj b := rfl

/-- The middle coefficient representation has the given action. -/
@[simp] theorem toShortComplex_X₂_ρ_apply (k : G) (b : B) :
    (S.toShortComplex.X₂).ρ k b = k • b := rfl

/-- The final coefficient representation has the given action. -/
@[simp] theorem toShortComplex_X₃_ρ_apply (k : G) (c : C) :
    (S.toShortComplex.X₃).ρ k c = k • c := rfl

end TauCeti.ContCohomology.DiscreteShortExact
