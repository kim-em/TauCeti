/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Inversions.DominantChamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import scripts.DocRoles

set_option doc.verso true

/-!
# The dot action of the Weyl group on weights

The *dot action* of the Weyl group of a base is the linear action conjugated by the translation by
the Weyl vector $`\rho`: $`w \cdot x = w (x + \rho) - \rho`. It is the action that the
highest-weight theory runs on, because it is the linear action recentred at the point $`-\rho`
rather than at the origin: $`-\rho` is its fixed point
({forward}`TauCeti.dotAction_neg_weylVector`), and a simple reflection acts by
$`s_i \cdot x = x - (\langle x, \alpha_i^\vee \rangle + 1) \alpha_i`, so its wall is
$`\langle x, \alpha_i^\vee \rangle = -1` instead of $`\langle x, \alpha_i^\vee \rangle = 0`.

Everything about it is a transport of the linear theory along the bijection $`x \mapsto x + \rho`,
and that is how this file is organized: {forward}`TauCeti.dotAction_add_weylVector` is the
equivariance of the shift, and every later statement is read off from a linear one through it. The
one place where the dot action is genuinely better behaved than the linear action is the closed
dominant chamber. The linear action is free only on the _interior_ of the chamber — a weight on a
wall is fixed by the reflection in that wall — whereas the dot action is free on the whole closed
chamber ({forward}`TauCeti.eq_one_of_dotAction_eq_self_of_mem_dominantChamber`), because the
$`\rho`-shift of a dominant weight is strictly dominant. That freeness is the separation statement
the highest-weight theory needs: distinct dominant weights lie in distinct dot orbits.

## Main definitions

* {forward}`TauCeti.dotAction`: the dot action $`w \cdot x = w (x + \rho) - \rho` of a Weyl-group
  element on a weight.
* {forward}`TauCeti.dotActionPerm`: the same, packaged as a group homomorphism into
  {forward_lean}`Equiv.Perm M`. The dot action is not registered as a {name}`MulAction` instance,
  since the weight space already carries the linear action of the Weyl group.
* {forward}`TauCeti.openDotDominantChamber`: the open dominant chamber of the dot action, the
  weights whose $`\rho`-shift is strictly dominant, equivalently those with
  $`-1 < \langle x, \alpha_i^\vee \rangle` for every simple root.

## Main results

* {forward}`TauCeti.dotAction_add_weylVector`: $`w \cdot x + \rho = w (x + \rho)`, the equivariance
  of the $`\rho`-shift, from which the action laws {forward}`TauCeti.dotAction_one` and
  {forward}`TauCeti.dotAction_mul` follow.
* {forward}`TauCeti.dotAction_ofIdx`: a simple reflection acts by
  $`s_i \cdot x = x - (\langle x, \alpha_i^\vee \rangle + 1) \alpha_i`, and
  {forward}`TauCeti.coroot'_dotAction_ofIdx`: it sends the pairing
  $`\langle x, \alpha_i^\vee \rangle` to $`-\langle x, \alpha_i^\vee \rangle - 2`.
* {forward}`RootPairing.dotAction_ofIdx_add_weylVector`: the reflection in any root $`\alpha` acts
  by $`s_\alpha \cdot x + \rho = s_\alpha (x + \rho)`.
* {forward}`TauCeti.dotAction_ofIdx_eq_self_iff`: the wall of $`s_i` for the dot action is
  $`\langle x, \alpha_i^\vee \rangle = -1`.
* {forward}`TauCeti.eq_one_of_dotAction_eq_self_of_mem_openDotDominantChamber`,
  {forward}`TauCeti.eq_of_dotAction_eq_of_mem_openDotDominantChamber` and
  {forward}`TauCeti.dotAction_injective_of_mem_openDotDominantChamber`: *the dot action is free on
  its own open dominant chamber*, which for a general coefficient ring may be strictly larger than
  the closed dominant chamber.
* {forward}`TauCeti.eq_one_of_dotAction_mem_dominantChamber` and
  {forward}`TauCeti.eq_one_of_dotAction_eq_self_of_mem_dominantChamber`: *the dot action is free on
  the closed dominant chamber*, and no nontrivial element keeps a dominant weight dominant.
* {forward}`TauCeti.eq_of_dotAction_eq_of_mem_dominantChamber` and
  {forward}`TauCeti.dotAction_eq_dotAction_iff_of_mem_dominantChamber`: *a dominant weight is the
  only dominant weight in its dot orbit*, and it is reached by a unique Weyl-group element.
* {forward}`TauCeti.dotAction_inv_zero`: $`w^{-1} \cdot 0` is minus the sum of the inversion set of
  $`w`.
* {forward}`TauCeti.inversionsFinset_injective`: *a Weyl-group element is determined by its
  inversion set*.
* {forward}`RootPairing.dotAction_sub_mem_rootSpan` and
  {forward}`RootPairing.toLinearMap_dotAction_apply_of_mem_corootKer_flip`: the dot action moves a
  weight by an element of the root span, so it preserves the pairing with every coweight killed by
  the roots. For the root datum of a reductive group these are the cocharacters of the connected
  centre, and all the weights of a dot orbit have the same restriction to the connected centre.

Since the Weyl-vector shift is a sum of roots,
$`w \rho - \rho = -\sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`
({name}`TauCeti.smul_weylVector_sub_weylVector`), {forward}`TauCeti.dotAction_eq_smul_sub_sum`
expresses the dot action as the linear action followed by a translation by a sum of roots. It
preserves every Weyl-stable lattice containing the roots, whether or not that lattice contains
$`\rho`. Any weight $`d` pairing to $`1` with every simple coroot may replace $`\rho` in the
definition, $`w \cdot x = w (x + d) - d`
({forward}`TauCeti.dotAction_eq_smul_add_sub_of_forall_coroot'_eq_one`), so an integral such $`d`
computes the dot action without leaving the lattice.

## Implementation notes

The dot action is deliberately _not_ a {name}`MulAction` instance on $`M`: the weight space already
carries the linear action of {name}`RootPairing.weylGroup`, and a second instance on the same pair
of types would be ambiguous. The action laws are therefore stated as plain lemmas, and
{forward}`TauCeti.dotActionPerm` collects them into a group homomorphism for consumers that want to
speak of orbits or stabilizers.

The definition needs $`2` to be invertible in the coefficient ring, since $`\rho` does; nothing else
here asks for more than the statement it appears in. In particular the action laws and the
$`\rho`-shift equivariance are proved with no crystallographic, reduced or order hypothesis, the
simple-reflection formulas add only what {name}`TauCeti.reflection_weylVector` needs, and the
ordered hypotheses appear only in the dominant-chamber section.

## References

The dot action $`w \cdot \lambda = w(\lambda+\rho) - \rho` is the linear Weyl action recentred at
$`-\rho`. For a semisimple Lie algebra it acts on {name}`Module.Dual` of $`H` over $`K`, for a
Cartan subalgebra $`H`; as with {name}`TauCeti.weylVector`, the combinatorics lives at the level of
an abstract root pairing, so the Lie-algebra version is a specialization rather than a rebuild.

The argument is the one in J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, GTM 9, Ch. III, §13.2 and Ch. VI, §23.3.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : _root_.RootPairing ι R M N)

variable [CharZero R] (b : P.Base) [Finite ι] [Invertible (2 : R)]

/-! ### The dot action and its action laws -/

/-- *The dot action* of the Weyl group on weights: $`w \cdot x = w (x + \rho) - \rho`, the linear
action conjugated by the translation by the Weyl vector {name}`TauCeti.weylVector`.

This is not a {name}`MulAction` instance: the weight space already carries the linear action of the
Weyl group, and the two would be ambiguous. {forward}`TauCeti.dotActionPerm` packages the action
laws as a group homomorphism. -/
noncomputable def dotAction (w : P.weylGroup) (x : M) : M :=
  w • (x + weylVector P b) - weylVector P b

/-- The dot action is the linear action conjugated by the translation by $`\rho`, by definition. -/
lemma dotAction_def (w : P.weylGroup) (x : M) :
    dotAction P b w x = w • (x + weylVector P b) - weylVector P b := by
  rw [dotAction]

/-- *The $`\rho`-shift is equivariant* from the dot action to the linear action: $`w \cdot x + \rho`
is $`w (x + \rho)`. Every statement below is read off from a linear statement through this identity.
-/
@[simp]
theorem dotAction_add_weylVector (w : P.weylGroup) (x : M) :
    dotAction P b w x + weylVector P b = w • (x + weylVector P b) := by
  rw [dotAction_def, sub_add_cancel]

/-- The dot action of a Weyl-group element on {lean}`x`, compared with a candidate value {lean}`y`,
is the linear action compared on the $`\rho`-shifts. -/
@[simp]
theorem dotAction_eq_iff {w : P.weylGroup} {x y : M} :
    dotAction P b w x = y ↔ w • (x + weylVector P b) = y + weylVector P b := by
  rw [← dotAction_add_weylVector P b w x, add_left_inj]

/-- The identity acts trivially for the dot action. -/
@[simp]
theorem dotAction_one (x : M) : dotAction P b 1 x = x := by
  rw [dotAction_def, one_smul, add_sub_cancel_right]

/-- The dot action is an action: it turns multiplication in the Weyl group into composition. -/
@[simp]
theorem dotAction_mul (v w : P.weylGroup) (x : M) :
    dotAction P b (v * w) x = dotAction P b v (dotAction P b w x) := by
  rw [dotAction_def, dotAction_def P b v, dotAction_add_weylVector, mul_smul]

/-- Undoing the dot action of {lean}`w` by the dot action of $`w^{-1}`. -/
@[simp]
theorem dotAction_inv_dotAction (w : P.weylGroup) (x : M) :
    dotAction P b w⁻¹ (dotAction P b w x) = x := by
  rw [← dotAction_mul, inv_mul_cancel, dotAction_one]

/-- Undoing the dot action of $`w^{-1}` by the dot action of {lean}`w`. -/
@[simp]
theorem dotAction_dotAction_inv (w : P.weylGroup) (x : M) :
    dotAction P b w (dotAction P b w⁻¹ x) = x := by
  rw [← dotAction_mul, mul_inv_cancel, dotAction_one]

/-- *The dot action, as a group homomorphism into the permutations of the weight space.* This is the
packaging of {name}`TauCeti.dotAction_one` and {name}`TauCeti.dotAction_mul` that lets a consumer
speak of dot orbits and dot stabilizers without a second {name}`MulAction` instance on the weight
space. -/
noncomputable def dotActionPerm : P.weylGroup →* Equiv.Perm M where
  toFun w :=
    { toFun := dotAction P b w
      invFun := dotAction P b w⁻¹
      left_inv := dotAction_inv_dotAction P b w
      right_inv := dotAction_dotAction_inv P b w }
  map_one' := Equiv.ext fun x ↦ dotAction_one P b x
  map_mul' v w := Equiv.ext fun x ↦ dotAction_mul P b v w x

@[simp]
lemma dotActionPerm_apply (w : P.weylGroup) (x : M) :
    dotActionPerm P b w x = dotAction P b w x := (rfl)

@[simp]
lemma dotActionPerm_symm_apply (w : P.weylGroup) (x : M) :
    (dotActionPerm P b w).symm x = dotAction P b w⁻¹ x := (rfl)

/-- The dot action of a Weyl-group element is injective on weights. -/
theorem dotAction_injective (w : P.weylGroup) : Function.Injective (dotAction P b w) :=
  (dotActionPerm P b w).injective

/-- *The dot action is faithful.* A Weyl-group element fixing every weight for the dot action
fixes every weight for the linear action, hence is the identity. -/
theorem dotActionPerm_injective : Function.Injective (dotActionPerm P b) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  refine _root_.RootPairing.weylGroup.eq_one_of_smul_eq_self fun y ↦ ?_
  have h := congrArg (fun e : Equiv.Perm M ↦ e (y - weylVector P b)) hw
  simp only [dotActionPerm_apply, Equiv.Perm.coe_one, id_eq] at h
  rw [dotAction_eq_iff, sub_add_cancel] at h
  exact h

/-- *$`-\rho` is the fixed point of the dot action*: the dot action is the linear action recentred
there. -/
@[simp]
theorem dotAction_neg_weylVector (w : P.weylGroup) :
    dotAction P b w (-weylVector P b) = -weylVector P b := by
  rw [dotAction_def, neg_add_cancel, smul_zero, zero_sub]

/-- A Weyl-group element fixes a weight for the dot action exactly when it fixes its $`\rho`-shift
for the linear action. -/
theorem dotAction_eq_self_iff {w : P.weylGroup} {x : M} :
    dotAction P b w x = x ↔ w • (x + weylVector P b) = x + weylVector P b :=
  dotAction_eq_iff P b

/-! ### Simple reflections -/

/-- A simple reflection is an involution for the dot action, as it is for the linear one. -/
theorem dotAction_ofIdx_involutive (i : ι) :
    Function.Involutive (dotAction P b (_root_.RootPairing.weylGroup.ofIdx P i)) := fun x ↦ by
  rw [← dotAction_mul, _root_.RootPairing.weylGroup.ofIdx_mul_self, dotAction_one]

section Reduced

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *A simple reflection acts by
$`s_i \cdot x = x - (\langle x, \alpha_i^\vee \rangle + 1) \alpha_i`* for the dot action: the linear
formula with the pairing raised by one. -/
theorem dotAction_ofIdx {i : ι} (hi : i ∈ b.support) (x : M) :
    dotAction P b (_root_.RootPairing.weylGroup.ofIdx P i) x
      = x - (P.coroot' i x + 1) • P.root i := by
  rw [dotAction_def, _root_.RootPairing.weylGroup.ofIdx_smul,
    _root_.RootPairing.Equiv.reflection_smul]
  exact reflection_add_weylVector_sub_weylVector P b hi x

/-- *A simple reflection sends the pairing $`\langle x, \alpha_i^\vee \rangle` to
$`-\langle x, \alpha_i^\vee \rangle - 2`* for the dot action. For $`sl_2`, where $`\alpha^\vee` is
the standard coroot, this is the statement that the dot action of the nontrivial Weyl element sends
the weight $`m` to $`-m - 2`. -/
theorem coroot'_dotAction_ofIdx {i : ι} (hi : i ∈ b.support) (x : M) :
    P.coroot' i (dotAction P b (_root_.RootPairing.weylGroup.ofIdx P i) x)
      = -P.coroot' i x - 2 := by
  rw [dotAction_ofIdx P b hi, map_sub, map_smul, smul_eq_mul,
    _root_.RootPairing.root_coroot'_eq_pairing, _root_.RootPairing.pairing_same]
  ring

/-- *The wall of $`s_i` for the dot action is $`\langle x, \alpha_i^\vee \rangle = -1`*, not
$`\langle x, \alpha_i^\vee \rangle = 0`: the dot action is the linear action recentred at $`-\rho`,
and $`\langle \rho, \alpha_i^\vee \rangle = 1`. -/
theorem dotAction_ofIdx_eq_self_iff {i : ι} (hi : i ∈ b.support) (x : M) :
    dotAction P b (_root_.RootPairing.weylGroup.ofIdx P i) x = x ↔ P.coroot' i x = -1 := by
  rw [dotAction_ofIdx P b hi, sub_eq_self]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (P.coroot' i) h
    rw [map_smul, smul_eq_mul, _root_.RootPairing.root_coroot'_eq_pairing,
      _root_.RootPairing.pairing_same, map_zero] at h2
    have h3 := congrArg (fun r : R ↦ r * ⅟(2 : R)) h2
    simp only [mul_assoc, mul_invOf_self, mul_one, zero_mul] at h3
    exact eq_neg_of_add_eq_zero_left h3
  · rw [h, neg_add_cancel, zero_smul]

end Reduced

/-! ### The dot action as a translated linear action -/

/-- *The dot action is the linear action followed by a translation by a sum of roots*:
$`w \cdot x = w x - \sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`. -/
theorem dotAction_eq_smul_sub_sum (w : P.weylGroup) (x : M) :
    dotAction P b w x = w • x - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  rw [dotAction_def, smul_add, add_sub_assoc, smul_weylVector_sub_weylVector, sub_eq_add_neg]

/-- *The dot translate $`w^{-1} \cdot 0` is minus the sum of the inversion set of {lean}`w`*:
$`w^{-1} \cdot 0 = -\sum_{\alpha > 0, w \alpha < 0} \alpha`. -/
theorem dotAction_inv_zero (w : P.weylGroup) :
    dotAction P b w⁻¹ 0 = -∑ i ∈ inversionsFinset P b w, P.root i := by
  rw [dotAction_eq_smul_sub_sum, smul_zero, zero_sub, inv_inv]

omit [Invertible (2 : R)] in
/-- *A Weyl-group element is determined by its inversion set*: if $`v` and $`w` make the same
positive roots negative, then $`v w^{-1}` keeps every positive root positive, so it is the identity.
-/
theorem inversionsFinset_injective [IsDomain R] [P.IsCrystallographic] [P.IsReduced] :
    Function.Injective fun w : P.weylGroup ↦ inversionsFinset P b w := by
  let := P.indexNeg
  intro v w h
  have hmem (j : ι) : j ∈ inversions P b v ↔ j ∈ inversions P b w := by
    simpa only [mem_inversionsFinset] using Finset.ext_iff.mp h j
  refine mul_inv_eq_one.mp (eq_one_of_mapsTo_posRoots (b := b) fun i hi ↦ ?_)
  obtain ⟨j, rfl⟩ := (P.weylGroupToPerm w).surjective i
  have hj := hmem j
  have hj' := hmem (-j)
  simp only [mem_inversions, P.weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not] at hj hj'
  simp only [mem_posRoots] at hi ⊢
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
  tauto

/-- *Any weight pairing to $`1` with every simple coroot may replace $`\rho` in the dot action*: if
$`\langle d, \alpha_i^\vee \rangle = 1` for every simple root, then $`w \cdot x = w (x + d) - d`. -/
theorem dotAction_eq_smul_add_sub_of_forall_coroot'_eq_one [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {d : M} (hd : ∀ i ∈ b.support, P.coroot' i d = 1) (w : P.weylGroup) (x : M) :
    dotAction P b w x = w • (x + d) - d := by
  rw [dotAction_eq_smul_sub_sum, smul_add, add_sub_assoc,
    smul_sub_eq_neg_sum_inversionsFinset_of_forall_coroot'_eq_one P b hd
      (IsUnit.isSMulRegular M (isUnit_of_invertible (2 : R))) w, sub_eq_add_neg]

/-! ### The open dominant chamber of the dot action -/

section DotChamber

variable [LinearOrder R]

/-- The *open dominant chamber of the dot action*: the weights whose $`\rho`-shift is strictly
dominant, equivalently ({forward}`TauCeti.mem_openDotDominantChamber_iff_neg_one_lt_coroot'`) those
with $`-1 < \langle x, \alpha_i^\vee \rangle` for every simple root $`\alpha_i`.

This, and not {name}`RootPairing.dominantChamber`, is the region the dot action is free on for a
general coefficient ring: the walls of the dot action sit at
$`\langle x, \alpha_i^\vee \rangle = -1` ({name}`TauCeti.dotAction_ofIdx_eq_self_iff`), so this is
the open chamber the dot action cuts out. Every dominant weight lies in it
({forward}`TauCeti.dominantChamber_subset_openDotDominantChamber`), and the containment may be
strict; for integral weights the two conditions agree, since
$`-1 < \langle x, \alpha_i^\vee \rangle` then forces $`0 \le \langle x, \alpha_i^\vee \rangle`. -/
def openDotDominantChamber : Set M := {x | x + weylVector P b ∈ openDominantChamber P b}

/-- Membership in the open dominant chamber of the dot action, as the strict dominance of the
$`\rho`-shift. -/
@[simp]
lemma mem_openDotDominantChamber (x : M) :
    x ∈ openDotDominantChamber P b ↔ x + weylVector P b ∈ openDominantChamber P b := Iff.rfl

end DotChamber

/-! ### Freeness on the chambers -/

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]

/-- The $`\rho`-shift of a weight whose dot translate is dominant is carried into the closed
dominant chamber by the linear action. This is the bridge to the linear freeness statements. -/
theorem smul_add_weylVector_mem_dominantChamber {w : P.weylGroup} {x : M}
    (hw : dotAction P b w x ∈ dominantChamber P b) :
    w • (x + weylVector P b) ∈ dominantChamber P b := by
  rw [← dotAction_add_weylVector]
  exact add_mem_dominantChamber P b hw
    (openDominantChamber_subset_dominantChamber P b (weylVector_mem_openDominantChamber P b))

/-- *The open dominant chamber of the dot action is cut out by
$`-1 < \langle x, \alpha_i^\vee \rangle`*, the walls of the simple reflections for the dot action
({name}`TauCeti.dotAction_ofIdx_eq_self_iff`). -/
lemma mem_openDotDominantChamber_iff_neg_one_lt_coroot' (x : M) :
    x ∈ openDotDominantChamber P b ↔ ∀ i ∈ b.support, -1 < P.coroot' i x := by
  rw [mem_openDotDominantChamber, mem_openDominantChamber]
  refine forall₂_congr fun i hi ↦ ?_
  rw [coroot'_add_weylVector P b hi]
  constructor <;> intro h <;> linarith

/-- *A dominant weight lies in the open dominant chamber of the dot action*, since the $`\rho`-shift
of a dominant weight is strictly dominant. -/
lemma dominantChamber_subset_openDotDominantChamber :
    dominantChamber P b ⊆ openDotDominantChamber P b :=
  fun x hx ↦ (mem_openDotDominantChamber P b x).mpr (add_weylVector_mem_openDominantChamber P b hx)

/-- The origin lies in the open dominant chamber of the dot action. -/
lemma zero_mem_openDotDominantChamber : (0 : M) ∈ openDotDominantChamber P b :=
  dominantChamber_subset_openDotDominantChamber P b (zero_mem_dominantChamber P b)

variable [P.flip.IsReduced]

/-! ### Freeness on the open chamber of the dot action -/

/-- *The dot action is free on its own open dominant chamber*: a Weyl-group element fixing a
weight with strictly dominant $`\rho`-shift is the identity.

This is the linear freeness on the open dominant chamber, transported along the $`\rho`-shift; the
freeness on the closed dominant chamber below is its special case, since a dominant weight has a
strictly dominant $`\rho`-shift. -/
theorem eq_one_of_dotAction_eq_self_of_mem_openDotDominantChamber (w : P.weylGroup) {x : M}
    (hx : x ∈ openDotDominantChamber P b) (hw : dotAction P b w x = x) : w = 1 :=
  eq_one_of_smul_eq_self_of_mem_openDominantChamber P b w ((mem_openDotDominantChamber P b x).mp hx)
    ((dotAction_eq_self_iff P b).mp hw)

/-- *A weight in the open chamber of the dot action is the only such weight in its dot orbit.*
This is the separation statement the alternating elements of the group algebra consume: distinct
weights of the open dot chamber lie in distinct dot orbits. -/
theorem eq_of_dotAction_eq_of_mem_openDotDominantChamber {w : P.weylGroup} {x y : M}
    (hx : x ∈ openDotDominantChamber P b) (hy : y ∈ openDotDominantChamber P b)
    (h : dotAction P b w x = y) : y = x := by
  have hone : w = 1 :=
    eq_one_of_smul_mem_dominantChamber P b w ((mem_openDotDominantChamber P b x).mp hx)
      (openDominantChamber_subset_dominantChamber P b
        (by rw [← dotAction_add_weylVector, h]; exact (mem_openDotDominantChamber P b y).mp hy))
  rw [← h, hone, dotAction_one]

/-- *The dot orbit map of a weight in the open dot chamber is injective*: no two Weyl-group
elements carry it to the same place. -/
theorem dotAction_injective_of_mem_openDotDominantChamber {x : M}
    (hx : x ∈ openDotDominantChamber P b) :
    Function.Injective fun w : P.weylGroup ↦ dotAction P b w x := by
  intro v w (h : dotAction P b v x = dotAction P b w x)
  have key : dotAction P b (w⁻¹ * v) x = x := by
    rw [dotAction_mul, h, dotAction_inv_dotAction]
  have := eq_one_of_dotAction_eq_self_of_mem_openDotDominantChamber P b (w⁻¹ * v) hx key
  rw [inv_mul_eq_one] at this
  exact this.symm

/-! ### Freeness on the closed dominant chamber -/

/-- *A Weyl-group element carrying a dominant weight to a dominant weight for the dot action is the
identity.* Unlike the linear action, where a weight on a wall of the chamber is fixed by the
reflection in that wall, the dot action leaves the closed dominant chamber no room: the
$`\rho`-shift of a dominant weight is _strictly_ dominant, and the linear action is free there. -/
theorem eq_one_of_dotAction_mem_dominantChamber (w : P.weylGroup) {x : M}
    (hx : x ∈ dominantChamber P b) (hw : dotAction P b w x ∈ dominantChamber P b) : w = 1 :=
  eq_one_of_smul_mem_dominantChamber P b w (add_weylVector_mem_openDominantChamber P b hx)
    (smul_add_weylVector_mem_dominantChamber P b hw)

/-- *The dot action is free on the closed dominant chamber*: a Weyl-group element fixing a
dominant weight for the dot action is the identity. -/
theorem eq_one_of_dotAction_eq_self_of_mem_dominantChamber (w : P.weylGroup) {x : M}
    (hx : x ∈ dominantChamber P b) (hw : dotAction P b w x = x) : w = 1 :=
  eq_one_of_dotAction_eq_self_of_mem_openDotDominantChamber P b w
    (dominantChamber_subset_openDotDominantChamber P b hx) hw

/-- A Weyl-group element carrying a dominant weight to a dominant weight for the dot action fixes
it. -/
theorem dotAction_eq_self_of_mem_dominantChamber (w : P.weylGroup) {x : M}
    (hx : x ∈ dominantChamber P b) (hw : dotAction P b w x ∈ dominantChamber P b) :
    dotAction P b w x = x := by
  rw [eq_one_of_dotAction_mem_dominantChamber P b w hx hw, dotAction_one]

/-- *A dominant weight is the only dominant weight in its dot orbit.* This is the separation
statement the highest-weight theory consumes: two dominant weights with the same central character
lie in one dot orbit, hence are equal. -/
theorem eq_of_dotAction_eq_of_mem_dominantChamber {w : P.weylGroup} {x y : M}
    (hx : x ∈ dominantChamber P b) (hy : y ∈ dominantChamber P b)
    (h : dotAction P b w x = y) : y = x := by
  rw [← h]
  exact dotAction_eq_self_of_mem_dominantChamber P b w hx (h ▸ hy)

/-- *The dot action separates dominant weights, and does so with a unique Weyl-group element.*
Two dot translates of dominant weights agree exactly when the weights agree and the Weyl-group
elements agree; in particular distinct dominant weights lie in distinct dot orbits. -/
theorem dotAction_eq_dotAction_iff_of_mem_dominantChamber {v w : P.weylGroup} {x y : M}
    (hx : x ∈ dominantChamber P b) (hy : y ∈ dominantChamber P b) :
    dotAction P b v x = dotAction P b w y ↔ x = y ∧ v = w := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hvw⟩ ↦ by rw [hxy, hvw]⟩
  have key : dotAction P b (w⁻¹ * v) x = y := by
    rw [dotAction_mul, h, dotAction_inv_dotAction]
  have hxy := (eq_of_dotAction_eq_of_mem_dominantChamber P b hx hy key).symm
  refine ⟨hxy, ?_⟩
  have := eq_one_of_dotAction_mem_dominantChamber P b (w⁻¹ * v) hx (key ▸ hy)
  rw [inv_mul_eq_one] at this
  exact this.symm

end Ordered

end TauCeti

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [CharZero R] (b : P.Base) [Finite ι] [Invertible (2 : R)]

/-- *The dot action of the reflection in a root, on the $`\rho`-shift*:
$`s_\alpha \cdot x + \rho = s_\alpha (x + \rho)` for every root $`\alpha`, simple or not. -/
theorem dotAction_ofIdx_add_weylVector (i : ι) (x : M) :
    dotAction P b (weylGroup.ofIdx P i) x + weylVector P b =
      P.reflection i (x + weylVector P b) := by
  rw [dotAction_add_weylVector, weylGroup.ofIdx_smul, Equiv.reflection_smul]

/-- *The dot action moves a weight by an element of the root span*: $`w \cdot x - x` is a
combination of roots. -/
theorem dotAction_sub_mem_rootSpan (w : P.weylGroup) (x : M) :
    dotAction P b w x - x ∈ P.rootSpan R := by
  rw [dotAction_def, sub_sub, add_comm (weylVector P b) x]
  exact weylGroup.smul_sub_mem_rootSpan w _

/-- *The dot action preserves the pairing with a coweight killed by every root*: {lean}`x` and
$`w \cdot x` pair to the same value with it. For the root datum of a reductive group these coweights
are the cocharacters of the connected centre, so all the weights of a dot orbit have the same
restriction to the connected centre. -/
theorem toLinearMap_dotAction_apply_of_mem_corootKer_flip {z : N} (hz : z ∈ P.flip.corootKer)
    (w : P.weylGroup) (x : M) : P.toLinearMap (dotAction P b w x) z = P.toLinearMap x z := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact toLinearMap_apply_eq_zero_of_mem_rootSpan hz (P.dotAction_sub_mem_rootSpan b w x)

end RootPairing
