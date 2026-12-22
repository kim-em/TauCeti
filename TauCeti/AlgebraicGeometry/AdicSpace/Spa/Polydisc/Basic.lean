/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.RingTheory.Huber.WeightedEval.Continuous
public import TauCeti.RingTheory.Huber.WeightedEval.Hom
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial

import TauCeti.RingTheory.Huber.WeightedEval.Perturbation
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The closed polydisc, its classical points and its translations

The _closed polydisc_ of dimension $`k` over a nonarchimedean ring $`A` is the adic spectrum
$`\operatorname{Spa}(A\langle T_1, \ldots, T_k\rangle, A\langle T_1, \ldots, T_k\rangle^\circ)` of
the restricted power series ring with its power-bounded subring as plus ring. For a complete
nonarchimedean field this is the closed unit polydisc of rigid geometry, the affinoid whose points
Wedhorn classifies in Example 7.57; the rings of Definition 7.56 are its quotients.

Its first points are the _classical_ ones, the "end points" of Wedhorn's picture. A point $`x` of
$`\operatorname{Spa}(A, A^\circ)` and a tuple $`a \in (A^\circ)^k` give the point
$`f \mapsto x (f (a))`: evaluation at $`a` is a continuous ring homomorphism
$`A\langle T\rangle \to A` (Wedhorn, Proposition 5.50), it carries $`A\langle T\rangle^\circ` into
$`A^\circ` because it retracts the continuous constant embedding
{name (full := TauCeti.Huber.weightedC)}`weightedC` — continuous ring homomorphisms do not preserve
power-boundedness in general — and the point is the pullback of $`x` along it. When $`x` has trivial
support, for instance whenever $`A` is a field, distinct tuples give distinct points.

The evaluation is taken along the identity of $`A`, so $`A` carries the hypotheses under which
Wedhorn's evaluation converges: complete, Hausdorff, and nonarchimedean as a uniform additive
group. For the polydisc itself, a nonarchimedean ring topology suffices.

Under the same hypotheses, evaluating along the constant embedding $`A \to A\langle T\rangle` at the
shifted variables $`T_i + a_i` translates the polydisc: $`f(T) \mapsto f(T + a)` is a continuous
ring endomorphism of $`A\langle T\rangle`, translations compose additively, and so each one is
invertible and preserves $`A\langle T\rangle^\circ`. Pulling a point back along a translation
recentres it, which is how the Gauss points of discs about arbitrary centres are obtained from those
about the origin. Following Mathlib's {name}`Polynomial.taylor` and {name}`Polynomial.taylorEquiv`
for the same substitution on polynomials, the translations are named
{forward (full := TauCeti.ValuationSpectrum.taylorHom)}`taylorHom` and
{forward (full := TauCeti.ValuationSpectrum.taylorEquiv)}`taylorEquiv`.

## Main definitions

* {forward}`TauCeti.ValuationSpectrum.closedPolydisc`: the closed polydisc
  $`\operatorname{Spa}(A\langle T\rangle, A\langle T\rangle^\circ)`, with
  {forward (full := TauCeti.ValuationSpectrum.mem_closedPolydisc_iff)}`mem_closedPolydisc_iff` as
  its membership rule.
* {forward}`TauCeti.ValuationSpectrum.evalAtHom`: evaluation of restricted power series at
  $`a \in (A^\circ)^k`, as a ring homomorphism from $`A\langle T\rangle` to $`A`.
* {forward}`TauCeti.ValuationSpectrum.evalAtPowerBoundedHom`: evaluation at a bundled tuple
  $`a \colon \operatorname{Fin}(k) \to A^\circ` as a ring homomorphism from $`A\langle T\rangle` to
  $`A` (with continuity {forward}`TauCeti.ValuationSpectrum.continuous_evalAtPowerBoundedHom` and
  generator simp lemmas {forward}`TauCeti.ValuationSpectrum.evalAtPowerBoundedHom_weightedX`,
  {forward}`TauCeti.ValuationSpectrum.evalAtPowerBoundedHom_weightedC`, and
  {forward}`TauCeti.ValuationSpectrum.evalAtPowerBoundedHom_weightedPolynomialHom`).
* {forward}`TauCeti.ValuationSpectrum.evalAtAlgHom`: the same evaluation as an algebra homomorphism
  from $`A\langle T\rangle` to $`A` over $`A`.
* {forward}`TauCeti.ValuationSpectrum.classicalPoint`: the classical point of the closed polydisc
  attached to a point of $`\operatorname{Spa}(A, A^\circ)` and a tuple $`a \in (A^\circ)^k`.
* {forward}`TauCeti.ValuationSpectrum.normClassicalPoint`: over a complete ultrametric normed field
  $`K`, the canonical classical point attached to $`\operatorname{normSpaPoint}(K)` and
  $`a \colon \operatorname{Fin}(k) \to K^\circ`.
* {forward}`TauCeti.ValuationSpectrum.rationalPoints`: the locus of $`K`-rational points of
  $`\operatorname{closedPolydisc}(k, K)`.
* {forward}`TauCeti.ValuationSpectrum.taylorHom`: the translation $`T_i \mapsto T_i + a_i` of
  $`A\langle T\rangle` by $`a \in (A^\circ)^k`.
* {forward}`TauCeti.ValuationSpectrum.taylorEquiv`: the same translation as a ring automorphism,
  with inverse the translation by $`-a`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.continuous_evalAtHom` and
  {forward}`TauCeti.ValuationSpectrum.evalAtHom_mem_powerBoundedSubring`: evaluation at $`a` is a
  morphism of Huber pairs $`(A\langle T\rangle, A\langle T\rangle^\circ) \to (A, A^\circ)`.
* {forward}`TauCeti.ValuationSpectrum.evalAtHom_weightedPolynomialHom`: on polynomials,
  {forward (full := TauCeti.ValuationSpectrum.evalAtHom)}`evalAtHom` agrees with
  {name}`MvPolynomial.eval`.
* {forward}`TauCeti.ValuationSpectrum.evalAtHom_surjective`: evaluation is surjective with closed
  kernel; over a field this kernel is a maximal ideal with residue field finite over the field.
* {forward}`TauCeti.ValuationSpectrum.classicalPoint_vle`: the classical point compares $`f` and
  $`g` as $`x` compares $`f(a)` and $`g(a)`.
* {forward}`TauCeti.ValuationSpectrum.classicalPoint_eq_normClassicalPoint`,
  {forward}`TauCeti.ValuationSpectrum.normClassicalPoint_mem_basicOpen_iff`,
  {forward}`TauCeti.ValuationSpectrum.normClassicalPoint_mem_rationalSubset_iff`,
  {forward}`TauCeti.ValuationSpectrum.range_normClassicalPoint_eq_rationalPoints`, and
  {forward}`TauCeti.ValuationSpectrum.range_classicalPoint_eq_rationalPoints`: every
  $`x \in \operatorname{Spa}(K, K^\circ)` yields
  {forward (full := TauCeti.ValuationSpectrum.normClassicalPoint)}`normClassicalPoint`, its
  basic-open and rational-subset membership reduces to norm inequalities on evaluations, and it
  sweeps out $`\operatorname{rationalPoints}(k, K)`.
* {forward}`TauCeti.ValuationSpectrum.classicalPoint_injective`: when $`x` has trivial support, the
  classical points are parametrised faithfully by $`(A^\circ)^k`;
  {forward}`TauCeti.ValuationSpectrum.classicalPoint_injective_of_isField` is the case of a field.
* {forward}`TauCeti.ValuationSpectrum.ne_classicalPoint_of_supp_eq_bot`: a point with trivial
  support is not classical.
* {forward}`TauCeti.ValuationSpectrum.hasSum_taylorHom`: $`f(T + a)` is the sum of the translated
  monomials of $`f`.
* {forward}`TauCeti.ValuationSpectrum.valuation_taylorHom_le`: a continuous valuation that bounds
  every monomial of $`f` by $`f`, and each shifted variable $`T_i + a_i` by $`T_i`, bounds
  $`f(T + a)` by $`f`.
* {forward}`TauCeti.ValuationSpectrum.valuation_taylorHom_eq`: a continuous valuation that bounds
  every monomial of every series $`g` by $`g`, and each shifted variable $`T_i + a_i` by $`T_i`, is
  invariant under translation by $`a`.
* {forward}`TauCeti.ValuationSpectrum.taylorHom_comp_taylorHom`: translating by $`b` and then by
  $`a` is translating by $`a + b`.
* {forward}`TauCeti.ValuationSpectrum.taylorHom_mem_powerBoundedSubring`: translation preserves
  $`A\langle T\rangle^\circ`.
* {forward}`TauCeti.ValuationSpectrum.evalAtHom_comp_taylorHom`: translating by $`a` and then
  evaluating at $`b` is evaluating at $`b + a`;
  {forward}`TauCeti.ValuationSpectrum.comap_taylorHom_classicalPoint` is the resulting recentring of
  classical points.
* {forward}`TauCeti.ValuationSpectrum.closedPolydisc_vle_weightedC_iff`: over an ultrametric normed
  field, points of the closed polydisc compare constants by their norms;
  {forward}`TauCeti.ValuationSpectrum.closedPolydisc_valuation_weightedC_le_iff` is the same
  statement for the values of a point, and the lemmas following it are its consequences for equal
  norms, for vanishing and for maxima.
* {forward}`TauCeti.ValuationSpectrum.valuation_weightedX_sub_weightedC_eq_of_lt` and
  {forward}`TauCeti.ValuationSpectrum.norm_sub_le_of_valuation_eq`: comparisons of the values of a
  point on linear polynomials $`T_i - b`, through the constant
  $`b_2 - b_1 = (T_i - b_1) - (T_i - b_2)`.
* {forward}`TauCeti.ValuationSpectrum.eq_classicalPoint_zero`,
  {forward}`TauCeti.ValuationSpectrum.subsingleton_closedPolydisc_zero`, and
  {forward}`TauCeti.ValuationSpectrum.range_classicalPoint_zero_eq_univ`: in dimension $`0`, every
  point of $`\operatorname{closedPolydisc}(0, K)` is the unique classical point.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 5.50,
  Definition 7.56 and Example 7.57.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

section Polydisc

variable (k : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- *The closed polydisc of dimension {lean}`k` over {lean}`A`*: the adic spectrum of the restricted
power series ring $`A\langle T_1, \ldots, T_k\rangle` with its power-bounded subring as plus ring.
Over a complete nonarchimedean field this is the closed unit polydisc (Wedhorn, Example 7.57 at
$`k = 1`). -/
noncomputable def closedPolydisc :
    Set (Spv (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) :=
  spa (powerBoundedSubring _)

/-- The set-level characterization of the closed polydisc. {name}`closedPolydisc` is not
{attr}`@[expose]`d, so its body is invisible across the module boundary and this equation is how
consumers apply set-level results to it — the same role {name}`spa_def` plays for {name}`spa`, which
is likewise unexposed. -/
lemma closedPolydisc_def :
    closedPolydisc k A =
      spa (powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight)) :=
  (rfl)

/-- Membership in the closed polydisc: a point of
$`\operatorname{Spv}(A\langle T_1, \ldots, T_k\rangle)` lies on the polydisc exactly when it is
continuous and sub-unit on the power-bounded elements. This is {name}`mem_spa_iff` specialized to
the polydisc, and is the elimination rule consumers use on a point of it. -/
@[simp]
lemma mem_closedPolydisc_iff
    (v : Spv (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) :
    v ∈ closedPolydisc k A ↔ v.IsContinuous ∧
      ∀ f ∈ powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight), v.toValuativeRel.vle f 1 := by
  rw [closedPolydisc_def, mem_spa_iff]

variable {k A} in
/-- The pullback of a point of the closed polydisc along the constant embedding
$`A \to A\langle T\rangle` is a point of $`\operatorname{Spa}(A, A^\circ)`. -/
theorem comap_weightedC_mem_spa (v : closedPolydisc k A) :
    comap (weightedC (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) v.val ∈
      spa (powerBoundedSubring A) :=
  comap_mem_spa (continuous_weightedC isWeightFamily_one_weight)
    (fun _ ha ↦ mem_powerBoundedSubring.mpr
      (isPowerBounded_weightedC _ (mem_powerBoundedSubring.mp ha)))
          (closedPolydisc_def k A ▸ v.property)

variable {k A} in
/-- The preimage of a basic open $`R(T/s)` ({name}`rationalSubset`) in the closed polydisc
{lean}`closedPolydisc k A` is open. -/
theorem isOpen_val_preimage_rationalSubset_closedPolydisc
    (T : Finset (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight))
    (s : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    IsOpen (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring _) T s :
      Set (closedPolydisc k A)) := by
  have h := isOpen_val_preimage_rationalSubset
    (powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) T s
  rw [← closedPolydisc_def] at h
  exact h

end Polydisc

section ClassicalPoints

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T3Space A]

/-- *Evaluation at $`a \in (A^\circ)^k`* as a ring homomorphism from
$`A\langle T_1, \ldots, T_k\rangle` to $`A`: Wedhorn's evaluation of restricted power series along
the identity of {lean}`A`, which converges because the coordinates of {lean}`a` are power-bounded.
-/
noncomputable def evalAtHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+* A :=
  weightedEvalHom isWeightFamily_one_weight continuousAt_id
    ((isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id A) a).2 ha)

/-- {name}`evalAtHom` is {name}`TauCeti.Huber.weightedEvalHom` along {lean}`RingHom.id A`. -/
theorem evalAtHom_eq_weightedEvalHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    evalAtHom a ha = weightedEvalHom isWeightFamily_one_weight continuousAt_id
      ((isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id A) a).2 ha) :=
  (rfl)

/-- *Evaluation at a bundled power-bounded tuple $`a \colon \operatorname{Fin}(k) \to A^\circ`* as a
ring homomorphism from $`A\langle T_1, \ldots, T_k\rangle` to $`A`. -/
noncomputable def evalAtPowerBoundedHom (a : Fin k → powerBoundedSubring A) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+* A :=
  evalAtHom (fun i ↦ (a i : A)) (fun i ↦ mem_powerBoundedSubring.mp (a i).property)

/-- Unfolding {lean}`evalAtPowerBoundedHom a` to {name}`evalAtHom` on the coerced tuple. -/
theorem evalAtPowerBoundedHom_apply (a : Fin k → powerBoundedSubring A)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtPowerBoundedHom a f =
      evalAtHom (fun i ↦ (a i : A)) (fun i ↦ mem_powerBoundedSubring.mp (a i).property) f :=
  (rfl)

/-- Evaluation at {lean}`a` is continuous. -/
theorem continuous_evalAtHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Continuous (evalAtHom a ha) :=
  continuous_weightedEvalHom _ _ _

/-- Evaluation at a bundled power-bounded tuple $`a \colon \operatorname{Fin}(k) \to A^\circ` is
continuous. -/
theorem continuous_evalAtPowerBoundedHom (a : Fin k → powerBoundedSubring A) :
    Continuous (evalAtPowerBoundedHom a) :=
  continuous_evalAtHom _ _

/-- Evaluation at {lean}`a` sends the variable $`T_i` to $`a_i`. -/
@[simp]
theorem evalAtHom_weightedX (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (i : Fin k) :
    evalAtHom a ha (weightedX _ isWeightFamily_one_weight i) = a i :=
  weightedEvalHom_weightedX _ _ _ i

/-- Evaluation at $`a \colon \operatorname{Fin}(k) \to A^\circ` sends the variable $`T_i` to
{lean}`(a i : A)`. -/
@[simp]
theorem evalAtPowerBoundedHom_weightedX (a : Fin k → powerBoundedSubring A) (i : Fin k) :
    evalAtPowerBoundedHom a (weightedX _ isWeightFamily_one_weight i) = (a i : A) :=
  evalAtHom_weightedX _ _ i

/-- Evaluation at {lean}`a` fixes the constants. -/
@[simp]
theorem evalAtHom_weightedC (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (c : A) :
    evalAtHom a ha (weightedC _ isWeightFamily_one_weight c) = c :=
  weightedEvalHom_weightedC _ _ _ c

/-- Evaluation at $`a \colon \operatorname{Fin}(k) \to A^\circ` fixes the constants. -/
@[simp]
theorem evalAtPowerBoundedHom_weightedC (a : Fin k → powerBoundedSubring A) (c : A) :
    evalAtPowerBoundedHom a (weightedC _ isWeightFamily_one_weight c) = c :=
  evalAtHom_weightedC _ _ c

/-- On polynomials, {lean}`evalAtHom a ha` agrees with {lean}`MvPolynomial.eval a`. -/
@[simp]
theorem evalAtHom_weightedPolynomialHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (p : MvPolynomial (Fin k) A) :
    evalAtHom a ha (weightedPolynomialHom _ isWeightFamily_one_weight p) =
      MvPolynomial.eval a p :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (evalAtHom a ha).comp (weightedPolynomialHom _ isWeightFamily_one_weight))
    (g := MvPolynomial.eval a) (fun _ ↦ by simp) (fun _ ↦ by simp)) p

/-- On polynomials, {lean}`evalAtPowerBoundedHom a` agrees with {name}`MvPolynomial.eval` at
$`(a \cdot : A)`. -/
@[simp]
theorem evalAtPowerBoundedHom_weightedPolynomialHom (a : Fin k → powerBoundedSubring A)
    (p : MvPolynomial (Fin k) A) :
    evalAtPowerBoundedHom a (weightedPolynomialHom _ isWeightFamily_one_weight p) =
      MvPolynomial.eval (fun i ↦ (a i : A)) p :=
  evalAtHom_weightedPolynomialHom _ _ p

/-- Evaluation at $`a \in (A^\circ)^k` as an {lean}`A`-algebra map
$`A\langle T_1, \ldots, T_k\rangle \to A`.
-/
noncomputable def evalAtAlgHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →ₐ[A] A :=
  { evalAtHom a ha with commutes' := evalAtHom_weightedC a ha }

/-- {name}`evalAtAlgHom` is {name}`evalAtHom` as a function. -/
@[simp]
theorem evalAtAlgHom_apply (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtAlgHom a ha f = evalAtHom a ha f :=
  (rfl)

/-- Evaluation at {lean}`a` is surjective, since it fixes the constants. -/
theorem evalAtHom_surjective (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Surjective (evalAtHom a ha) :=
  fun c ↦ ⟨weightedC _ isWeightFamily_one_weight c, evalAtHom_weightedC a ha c⟩

/-- The kernel of evaluation at {lean}`a` is closed, as the kernel of a continuous map to a
Hausdorff ring. -/
theorem isClosed_ker_evalAtHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    IsClosed (RingHom.ker (evalAtHom a ha) : Set (weightedRestrictedSubring
      (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)) :=
  isClosed_singleton.preimage (continuous_evalAtHom a ha)

section Field

variable {K : Type*} [Field K] [UniformSpace K] [IsUniformAddGroup K] [NonarchimedeanRing K]
  [CompleteSpace K] [T3Space K]

/-- The kernel of evaluation at {lean}`a`, the maximal ideal of the {lean}`K`-rational point
{lean}`a` of the closed polydisc. -/
instance isMaximal_ker_evalAtHom (a : Fin k → K) (ha : ∀ i, IsPowerBounded (a i)) :
    (RingHom.ker (evalAtHom a ha)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalAtHom_surjective a ha)

/-- The residue field of $`K\langle T_1, \ldots, T_k\rangle` at the kernel of evaluation at
{lean}`a` is {lean}`K`, so it is finite over {lean}`K`. -/
instance finiteDimensional_quotient_ker_evalAtHom (a : Fin k → K)
    (ha : ∀ i, IsPowerBounded (a i)) :
    FiniteDimensional K (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K))
      isWeightFamily_one_weight ⧸ RingHom.ker (evalAtHom a ha)) :=
  Module.Finite.equiv (Ideal.quotientKerAlgEquivOfSurjective (f := evalAtAlgHom a ha)
    (evalAtHom_surjective a ha)).symm.toLinearEquiv

end Field

/-- Evaluation at {lean}`a` carries $`A\langle T\rangle^\circ` into $`A^\circ`. Together with
{name}`continuous_evalAtHom` this makes evaluation a morphism of Huber pairs
$`(A\langle T\rangle, A\langle T\rangle^\circ) \to (A, A^\circ)`. -/
theorem evalAtHom_mem_powerBoundedSubring (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : f ∈ powerBoundedSubring _) : evalAtHom a ha f ∈ powerBoundedSubring A := by
  -- A continuous ring homomorphism need not preserve power-boundedness; this one does because it
  -- retracts `weightedC`, so `IsPowerBounded.map`'s surjectivity-onto-neighbourhoods side condition
  -- holds: every neighbourhood `V` of zero in `A` is hit from the neighbourhood `C⁻¹ V` upstairs.
  refine mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp hf).map (continuous_evalAtHom a ha).continuousAt fun V hV ↦ ?_)
  -- `C⁻¹ V` is a neighbourhood of zero and evaluation maps `C c` back to `c`.
  refine Filter.mem_of_superset
    ((continuous_weightedC isWeightFamily_one_weight).continuousAt.preimage_mem_nhds
      (by rwa [map_zero])) fun c hc ↦ ?_
  exact ⟨_, hc, evalAtHom_weightedC a ha c⟩

/-- *The classical point of the closed polydisc* attached to a point {lean}`x` of
$`\operatorname{Spa}(A, A^\circ)` and a tuple $`a \in (A^\circ)^k`: the pullback of {lean}`x` along
evaluation at {lean}`a`, the valuation $`f \mapsto x (f (a))`. -/
noncomputable def classicalPoint (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) : closedPolydisc k A :=
  spaComap (evalAtHom a ha) (continuous_evalAtHom a ha) _ _
    (fun _ hf ↦ evalAtHom_mem_powerBoundedSubring a ha hf) x

/-- The classical point at {lean}`a` is the pullback of {lean}`x` along evaluation at {lean}`a`. -/
theorem classicalPoint_val (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) :
    (classicalPoint x a ha).val = comap (evalAtHom a ha) x.val := by
  rw [classicalPoint, spaComap_val]

/-- The classical point at {lean}`a` compares {lean}`f` and {lean}`g` as {lean}`x` compares their
values at {lean}`a`: the elimination rule that rewrites a comparison at a classical point into one
after {name}`evalAtHom`. -/
@[simp]
theorem classicalPoint_vle (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i))
    (f g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    (classicalPoint x a ha).val.toValuativeRel.vle f g ↔
      x.val.toValuativeRel.vle (evalAtHom a ha f) (evalAtHom a ha g) := by
  rw [classicalPoint, spaComap_val, comap_vle]

/-- *Distinct tuples give distinct classical points* when {lean}`x` has trivial support. The
hypothesis is {lean}`ValuativeRel.supp = ⊥` for {lean}`x`, written out: the valuative relation here
is the term {lean}`x.1.toValuativeRel`, not an instance, so {name}`ValuativeRel.supp` is not
directly available. -/
theorem classicalPoint_injective (x : spa (powerBoundedSubring A))
    (hx : ∀ c : A, x.val.toValuativeRel.vle c 0 → c = 0) :
    Function.Injective fun a : {a : Fin k → A // ∀ i, IsPowerBounded (a i)} ↦
      classicalPoint x a.val a.property := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  -- The witness separating the tuples is `Tᵢ - bᵢ`: it evaluates to `0` at `b`, and to `aᵢ - bᵢ`
  -- at `a`, so equality of the two points forces `aᵢ - bᵢ` into the support.
  refine Subtype.ext (funext fun i ↦ sub_eq_zero.mp (hx _ ?_))
  have h' := congrArg (fun y : closedPolydisc k A ↦ y.val.toValuativeRel.vle
    (weightedX _ isWeightFamily_one_weight i - weightedC _ isWeightFamily_one_weight (b i)) 0) h
  simp only [classicalPoint_vle, map_sub, map_zero, evalAtHom_weightedX, evalAtHom_weightedC,
    sub_self] at h'
  exact h'.mpr (x.val.toValuativeRel.vle_refl 0)

/-- Over a field every point of $`\operatorname{Spa}(A, A^\circ)` has trivial support, so the
classical points are parametrised faithfully by $`(A^\circ)^k`. -/
theorem classicalPoint_injective_of_isField (hA : IsField A) (x : spa (powerBoundedSubring A)) :
    Function.Injective fun a : {a : Fin k → A // ∀ i, IsPowerBounded (a i)} ↦
      classicalPoint x a.val a.property :=
  classicalPoint_injective x fun c hc ↦ by
    -- Mathlib's `ValuativeRel.vle_zero_iff` says exactly this over a division ring, but wants
    -- `[DivisionRing K]` and the relation as an instance. Installing `hA.toField` routes
    -- `Semiring A` through `Field.toSemifield.toDivisionSemiring.toSemiring`, defeq to but not
    -- syntactically `CommRing.toCommSemiring.toSemiring`, so `x.1.toValuativeRel` stops
    -- typechecking against it. Inverting `c` is shorter than transporting across that diamond.
    by_contra hne
    obtain ⟨d, hd⟩ := hA.mul_inv_cancel hne
    have h := x.val.toValuativeRel.mul_vle_mul_left hc d
    rw [hd, zero_mul] at h
    exact x.val.toValuativeRel.not_vle_one_zero h

/-- *A point with trivial support is not classical*: the classical point at {lean}`a` kills
$`T_0 - a_0`, which is nonzero. -/
theorem ne_classicalPoint_of_supp_eq_bot [NeZero k] (p : closedPolydisc k A)
    (hp : p.val.supp = ⊥) (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) : p ≠ classicalPoint x a ha := by
  -- `Spv A` is empty when `A` is trivial, and `x` is a point of it
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun h ↦ IsEmpty.false x.val
  rintro rfl
  have hmem : weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight 0 -
      weightedC _ isWeightFamily_one_weight (a 0) ∈ (classicalPoint x a ha).val.supp := by
    rw [mem_supp_iff, classicalPoint_vle]
    simp
  rw [hp, Ideal.mem_bot, sub_eq_zero] at hmem
  -- the variable and a constant differ in their coefficient of `T₀`
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) (congrArg Subtype.val hmem)
  simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C] at hcoeff

end ClassicalPoints

section Translation

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T3Space A]

/-- *Translation by $`a \in (A^\circ)^k`*: the substitution $`T_i \mapsto T_i + a_i`, as a ring
endomorphism of $`A\langle T_1, \ldots, T_k\rangle`. It is Wedhorn's evaluation of restricted power
series along the constant embedding $`A \to A\langle T\rangle`, at the power-bounded tuple
$`(T_i + a_i)_i`, so it is the perturbation {name}`TauCeti.Huber.perturbX` by the constants $`a_i`.
This is the restricted power series analogue of Mathlib's {name}`Polynomial.taylor`. -/
noncomputable def taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  (perturbX (fun i ↦ weightedC _ isWeightFamily_one_weight (a i))
    fun i ↦ isPowerBounded_weightedC _ (ha i)).toRingHom

/-- *The translate of {lean}`f` is the sum of its translated monomials*: $`f(T + a)` is the sum of
the terms $`f_\nu (T + a)^\nu`, where $`f_\nu` is the coefficient of $`T^\nu` in {lean}`f`. -/
theorem hasSum_taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    HasSum (fun ν : Fin k →₀ ℕ ↦
        weightedC _ isWeightFamily_one_weight
            (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) *
          ∏ i, (weightedX _ isWeightFamily_one_weight i +
            weightedC _ isWeightFamily_one_weight (a i)) ^ ν i)
      (taylorHom a ha f) :=
  hasSum_perturbX _ _ f

/-- Translation is continuous. -/
theorem continuous_taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Continuous (taylorHom a ha) :=
  continuous_perturbX _ _

/-- *A continuous valuation bounded on monomials is bounded on translates.* Let {lean}`v` be a
continuous valuation on $`A\langle T_1, \ldots, T_k\rangle` with $`v (T_i + a_i) \le v (T_i)` for
every $`i`. If every monomial $`f_\nu T^\nu` of {lean}`f` has $`v(f_\nu T^\nu) \le v(f)`, then
$`v (f(T + a)) \le v f`: each translated monomial $`f_\nu (T + a)^\nu` has value at most
$`v(f_\nu T^\nu)`, and they sum to $`f(T + a)` inside the closed subgroup {lean}`{g | v g ≤ v f}`.
-/
theorem valuation_taylorHom_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {v : Valuation (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight) Γ₀} (hv : v.IsContinuous)
    (hX : ∀ i, v (weightedX _ isWeightFamily_one_weight i +
      weightedC _ isWeightFamily_one_weight (a i)) ≤ v (weightedX _ isWeightFamily_one_weight i))
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : ∀ ν : Fin k →₀ ℕ, v (weightedC _ isWeightFamily_one_weight
        (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) *
      ∏ i, weightedX _ isWeightFamily_one_weight i ^ ν i) ≤ v f) :
    v (taylorHom a ha f) ≤ v f := by
  -- `{g | v g ≤ v f}` is closed: an open subgroup if `v f ≠ 0`, and the support otherwise
  have hclosed : IsClosed (SetLike.coe (v.leAddSubgroup (v f))) := by
    rcases eq_or_ne (v f) 0 with h0 | h0
    · have hsupp : SetLike.coe (v.leAddSubgroup (v f)) = v.supp :=
        Set.ext fun g ↦ by simp [h0]
      exact hsupp ▸ hv.isClosed_supp
    · exact AddSubgroup.isClosed_of_isOpen _ (hv.isOpen_le h0)
  refine hclosed.mem_of_tendsto (hasSum_taylorHom a ha f)
    (Filter.Eventually.of_forall fun _ ↦ (v.leAddSubgroup (v f)).sum_mem fun ν _ ↦ ?_)
  rw [Valuation.mem_leAddSubgroup_iff]
  refine le_trans ?_ (hf ν)
  simp only [map_mul, map_prod, map_pow]
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ ↦ pow_le_pow_left (hX i) _) _

/-- Translation fixes the constants. -/
@[simp]
theorem taylorHom_weightedC (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (c : A) :
    taylorHom a ha (weightedC _ isWeightFamily_one_weight c) =
      weightedC _ isWeightFamily_one_weight c :=
  perturbX_weightedC _ _ c

/-- Translation by {lean}`a` sends the variable $`T_i` to $`T_i + a_i`. -/
@[simp]
theorem taylorHom_weightedX (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (i : Fin k) :
    taylorHom a ha (weightedX _ isWeightFamily_one_weight i) =
      weightedX _ isWeightFamily_one_weight i + weightedC _ isWeightFamily_one_weight (a i) :=
  perturbX_weightedX _ _ i

/-- Translation by zero is the identity. -/
@[simp]
theorem taylorHom_zero :
    taylorHom (0 : Fin k → A) (fun _ ↦ isPowerBounded_zero) =
      RingHom.id (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight) :=
  weightedRestrictedSubring_ringHom_ext_of_continuous _ (continuous_taylorHom _ _)
    continuous_id (by simp) (by simp)

/-- *Translations compose additively*: translating by {lean}`b` and then by {lean}`a` is translating
by $`a + b`. -/
theorem taylorHom_comp_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i)) :
    (taylorHom a ha).comp (taylorHom b hb) =
      taylorHom (a + b) (fun i ↦ (ha i).add (hb i)) :=
  weightedRestrictedSubring_ringHom_ext_of_continuous _
    ((continuous_taylorHom a ha).comp (continuous_taylorHom b hb))
    (continuous_taylorHom _ _) (by simp) (by simp [add_assoc])

/-- *Translations compose additively*, applied to a series. -/
@[simp]
theorem taylorHom_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    taylorHom a ha (taylorHom b hb f) = taylorHom (a + b) (fun i ↦ (ha i).add (hb i)) f :=
  RingHom.congr_fun (taylorHom_comp_taylorHom a b ha hb) f

/-- Translation by $`-a` undoes translation by {lean}`a`. -/
theorem taylorHom_neg_taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    taylorHom (-a) (fun i ↦ (ha i).neg) (taylorHom a ha f) = f := by
  simp

/-- Translation by {lean}`a` undoes translation by $`-a`. -/
theorem taylorHom_taylorHom_neg (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    taylorHom a ha (taylorHom (-a) (fun i ↦ (ha i).neg) f) = f := by
  simp

/-- *A continuous valuation bounded on monomials is invariant under translation.* Let {lean}`v` be a
continuous valuation on $`A\langle T_1, \ldots, T_k\rangle` that bounds every monomial
$`g_\nu T^\nu` of every series $`g` by $`v(g)`, with $`v (T_i + a_i) \le v (T_i)` for every $`i`.
Then $`v(f(T + a)) = v(f)` for every series {lean}`f`. -/
theorem valuation_taylorHom_eq {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {v : Valuation (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight) Γ₀} (hv : v.IsContinuous)
    (hX : ∀ i, v (weightedX _ isWeightFamily_one_weight i +
      weightedC _ isWeightFamily_one_weight (a i)) ≤ v (weightedX _ isWeightFamily_one_weight i))
    (hmono : ∀ (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight) (ν : Fin k →₀ ℕ), v (weightedC _ isWeightFamily_one_weight
        (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) *
      ∏ i, weightedX _ isWeightFamily_one_weight i ^ ν i) ≤ v f)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    v (taylorHom a ha f) = v f := by
  have hX' : ∀ i, v (weightedX _ isWeightFamily_one_weight i +
      weightedC _ isWeightFamily_one_weight (-a i)) ≤ v (weightedX _ isWeightFamily_one_weight i) :=
    fun i ↦ by
      -- the constant term of `Tᵢ + aᵢ` is `aᵢ`, so `v aᵢ ≤ v (Tᵢ + aᵢ) ≤ v Tᵢ`
      have hC := hmono (weightedX _ isWeightFamily_one_weight i +
        weightedC _ isWeightFamily_one_weight (a i)) 0
      simp [coe_weightedX, coe_weightedC] at hC
      rw [map_neg, ← sub_eq_add_neg]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl (hC.trans (hX i)))
  refine le_antisymm (valuation_taylorHom_le a ha hv hX (hmono f)) ?_
  simpa only [taylorHom_neg_taylorHom] using
    valuation_taylorHom_le (-a) (fun i ↦ (ha i).neg) hv hX' (hmono (taylorHom a ha f))

/-- *Translation by $`a \in (A^\circ)^k` as a ring automorphism* of
$`A\langle T_1, \ldots, T_k\rangle`, with inverse the translation by $`-a`. -/
noncomputable def taylorEquiv (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ≃+*
      weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  RingEquiv.ofRingHom (taylorHom a ha) (taylorHom (-a) fun i ↦ (ha i).neg)
    (RingHom.ext (taylorHom_taylorHom_neg a ha))
    (RingHom.ext (taylorHom_neg_taylorHom a ha))

/-- The automorphism {lean}`taylorEquiv a ha` acts as {lean}`taylorHom a ha`. -/
@[simp]
theorem coe_taylorEquiv (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    ⇑(taylorEquiv a ha) = taylorHom a ha :=
  (rfl)

/-- The inverse of {lean}`taylorEquiv a ha` is the translation by $`-a`. -/
@[simp]
theorem coe_taylorEquiv_symm (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    ⇑(taylorEquiv a ha).symm = taylorHom (-a) fun i ↦ (ha i).neg :=
  (rfl)

/-- Translation is injective. -/
theorem taylorHom_injective (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Injective (taylorHom a ha) :=
  (taylorEquiv a ha).injective

/-- Translation is surjective. -/
theorem taylorHom_surjective (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Surjective (taylorHom a ha) :=
  (taylorEquiv a ha).surjective

/-- Translation carries $`A\langle T\rangle^\circ` into itself, so it is an endomorphism of the
Huber pair $`(A\langle T\rangle, A\langle T\rangle^\circ)` and {name}`spaComap` along it maps the
closed polydisc to itself. -/
theorem taylorHom_mem_powerBoundedSubring (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : f ∈ powerBoundedSubring _) : taylorHom a ha f ∈ powerBoundedSubring _ :=
  mem_powerBoundedSubring.mpr ((isPowerBounded_ringEquiv_iff (taylorEquiv a ha)
    (continuous_taylorHom a ha) (continuous_taylorHom _ _)).mpr
      (mem_powerBoundedSubring.mp hf))

/-- *Evaluating a translate*: translating by {lean}`a` and then evaluating at {lean}`b` is
evaluating at $`b + a`. -/
theorem evalAtHom_comp_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i)) :
    (evalAtHom b hb).comp (taylorHom a ha) = evalAtHom (b + a) (fun i ↦ (hb i).add (ha i)) :=
  weightedRestrictedSubring_ringHom_ext_of_continuous _
    ((continuous_evalAtHom b hb).comp (continuous_taylorHom a ha))
    (continuous_evalAtHom _ _) (by simp) (by simp)

/-- *Evaluating a translate*, applied to a series: $`f(T + a)` at {lean}`b` is $`f(b + a)`. -/
@[simp]
theorem evalAtHom_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtHom b hb (taylorHom a ha f) = evalAtHom (b + a) (fun i ↦ (hb i).add (ha i)) f :=
  RingHom.congr_fun (evalAtHom_comp_taylorHom a b ha hb) f

/-- *Translating recentres classical points*: pulling the classical point at {lean}`b` back along
the translation $`T \mapsto T + a` gives the classical point at $`b + a`. -/
theorem comap_taylorHom_classicalPoint (x : spa (powerBoundedSubring A)) (a b : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) (hb : ∀ i, IsPowerBounded (b i)) :
    comap (taylorHom a ha) (classicalPoint x b hb).val =
      (classicalPoint x (b + a) fun i ↦ (hb i).add (ha i)).val := by
  rw [classicalPoint, classicalPoint, spaComap_val, spaComap_val,
    ← Function.comp_apply (f := comap _), ← comap_comp, evalAtHom_comp_taylorHom]

end Translation

section FieldConstants

variable {K : Type*} [Field K] [TopologicalSpace K] [NonarchimedeanRing K]

/-- A point of the closed polydisc vanishes on a constant only at $`0`. -/
@[simp]
theorem closedPolydisc_valuation_weightedC_eq_zero_iff {k : ℕ} (v : closedPolydisc k K) (x : K) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) = 0 ↔
      x = 0 :=
  (v.val.valuation.comap (weightedC _ isWeightFamily_one_weight)).zero_iff

end FieldConstants

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NonarchimedeanRing K]

/-- *Every point of the closed polydisc compares constants by their norms*: its pullback along the
constant embedding $`K \to K\langle T\rangle` is a point of $`\operatorname{Spa}(K, K^\circ)`. -/
@[simp]
theorem closedPolydisc_vle_weightedC_iff {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    v.val.toValuativeRel.vle (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x)
        (weightedC _ isWeightFamily_one_weight y) ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← vle_iff_norm_le_of_mem_spa (comap_weightedC_mem_spa v), comap_vle]

/-- A point of the closed polydisc compares the values of constants by their norms. -/
theorem closedPolydisc_valuation_weightedC_le_iff {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) ≤
        v.val.valuation (weightedC _ isWeightFamily_one_weight y) ↔ ‖x‖ ≤ ‖y‖ := by
  rw [valuation_le_iff, closedPolydisc_vle_weightedC_iff]

/-- The canonical valuation at a point of the closed polydisc strictly compares constants by
their norms. -/
-- Not `@[simp]`: `valuation_lt_iff` rewrites the left-hand side.
@[grind =]
theorem closedPolydisc_valuation_weightedC_lt_iff {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) <
        v.val.valuation (weightedC _ isWeightFamily_one_weight y) ↔ ‖x‖ < ‖y‖ := by
  simp only [lt_iff_le_not_ge, closedPolydisc_valuation_weightedC_le_iff]

/-- A point of the closed polydisc gives constants of equal norm equal values. -/
theorem closedPolydisc_valuation_weightedC_eq_of_norm_eq {k : ℕ} (v : closedPolydisc k K)
    {x y : K} (h : ‖x‖ = ‖y‖) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight y) :=
  le_antisymm ((closedPolydisc_valuation_weightedC_le_iff v x y).mpr h.le)
    ((closedPolydisc_valuation_weightedC_le_iff v y x).mpr h.ge)

/-- The larger of the values of two constants at a point of the closed polydisc is the value of
the one of larger norm. -/
theorem closedPolydisc_max_valuation_weightedC {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    max (v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x))
        (v.val.valuation (weightedC _ isWeightFamily_one_weight y)) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight (if ‖x‖ ≤ ‖y‖ then y else x)) := by
  split_ifs with h
  · exact max_eq_right ((closedPolydisc_valuation_weightedC_le_iff v x y).mpr h)
  · exact max_eq_left ((closedPolydisc_valuation_weightedC_le_iff v y x).mpr (le_of_not_ge h))

omit [IsUltrametricDist K] in
/-- The constant $`b_2 - b_1` is the difference $`(T_i - b_1) - (T_i - b_2)`. -/
private theorem weightedC_sub_eq_sub_sub {k : ℕ} (i : Fin k) (b₁ b₂ : K) :
    (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight (b₂ - b₁) :
        weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) =
      (weightedX _ isWeightFamily_one_weight i - weightedC _ isWeightFamily_one_weight b₁) -
        (weightedX _ isWeightFamily_one_weight i - weightedC _ isWeightFamily_one_weight b₂) := by
  rw [map_sub]
  ring

omit [IsUltrametricDist K] in
/-- If $`v(T_i - b_2) < v(T_i - b_1)` at a point {lean}`v` of the closed polydisc, then
$`v(T_i - b_1)` is the value of the constant $`b_2 - b_1`. -/
theorem valuation_weightedX_sub_weightedC_eq_of_lt {k : ℕ} {v : closedPolydisc k K} {i : Fin k}
    {b₁ b₂ : K}
    (h : v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₂) <
      v.val.valuation (weightedX _ isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₁)) :
    v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₁) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight (b₂ - b₁)) := by
  rw [weightedC_sub_eq_sub_sub i, v.val.valuation.map_sub_eq_of_lt_left h]

/-- If $`v(T_i - b_1) = v(e_1)`, $`v(T_i - b_2) = v(e_2)` and $`\|e_2\| \le \|e_1\|` at a point
{lean}`v` of the closed polydisc, then $`\|b_2 - b_1\| \le \|e_1\|`. -/
theorem norm_sub_le_of_valuation_eq {k : ℕ} {v : closedPolydisc k K} {i : Fin k}
    {b₁ b₂ e₁ e₂ : K}
    (h₁ : v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₁) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight e₁))
    (h₂ : v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₂) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight e₂)) (he : ‖e₂‖ ≤ ‖e₁‖) :
    ‖b₂ - b₁‖ ≤ ‖e₁‖ := by
  rw [← closedPolydisc_valuation_weightedC_le_iff v, weightedC_sub_eq_sub_sub i]
  refine (Valuation.map_sub _ _ _).trans (max_le h₁.le ?_)
  rwa [h₂, closedPolydisc_valuation_weightedC_le_iff]

section Complete

variable {k : ℕ} [CompleteSpace K]

/-- *The canonical classical point of {lean}`closedPolydisc k K`* attached to an integral tuple
$`a \colon \operatorname{Fin}(k) \to K^\circ`, obtained by pulling back the canonical norm point
{lean}`normSpaPoint K` along evaluation at {lean}`a`. -/
noncomputable def normClassicalPoint (a : Fin k → powerBoundedSubring K) :
    closedPolydisc k K :=
  classicalPoint (normSpaPoint K) (fun i ↦ (a i : K))
    (fun i ↦ mem_powerBoundedSubring.mp (a i).property)

/-- Unfolding equation for {name}`normClassicalPoint`. -/
theorem normClassicalPoint_def (a : Fin k → powerBoundedSubring K) :
    normClassicalPoint a =
      classicalPoint (normSpaPoint K) (fun i ↦ (a i : K))
        (fun i ↦ mem_powerBoundedSubring.mp (a i).property) :=
  (rfl)

/-- Every classical point attached to any $`x \in \operatorname{Spa}(K, K^\circ)` equals
{name}`normClassicalPoint`. -/
theorem classicalPoint_eq_normClassicalPoint (x : spa (powerBoundedSubring K)) (a : Fin k → K)
    (ha : ∀ i, IsPowerBounded (a i)) :
    classicalPoint x a ha =
      normClassicalPoint fun i ↦ ⟨a i, mem_powerBoundedSubring.mpr (ha i)⟩ := by
  rw [Subsingleton.elim x (normSpaPoint K), normClassicalPoint_def]

/-- {lean}`normClassicalPoint a` compares series by the norms of their evaluations at {lean}`a`. -/
@[simp]
theorem normClassicalPoint_vle (a : Fin k → powerBoundedSubring K)
    (f g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (normClassicalPoint a).val.toValuativeRel.vle f g ↔
      ‖evalAtPowerBoundedHom a f‖ ≤ ‖evalAtPowerBoundedHom a g‖ := by
  rw [normClassicalPoint_def, classicalPoint_vle,
    vle_iff_norm_le_of_mem_spa (normSpaPoint K).property, evalAtPowerBoundedHom_apply,
    evalAtPowerBoundedHom_apply]

/-- Membership of {lean}`normClassicalPoint a` in a basic open
$`\operatorname{Spv}(K\langle T\rangle)(f/s)` is the norm inequality $`\|f(a)\| \le \|s(a)\|`
together with $`s(a) \ne 0`. -/
theorem normClassicalPoint_mem_basicOpen_iff (a : Fin k → powerBoundedSubring K)
    (f s : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (normClassicalPoint a).val ∈ basicOpen f s ↔
      ‖evalAtPowerBoundedHom a f‖ ≤ ‖evalAtPowerBoundedHom a s‖ ∧
      evalAtPowerBoundedHom a s ≠ 0 := by
  simp only [mem_basicOpen_iff, normClassicalPoint_vle, map_zero, norm_zero, norm_le_zero_iff]

/-- Membership of {lean}`normClassicalPoint a` in a rational subset $`R(T/s)` of
{lean}`closedPolydisc k K` is the family of norm inequalities $`\|t(a)\| \le \|s(a)\|` for
$`t \in T` together with $`s(a) \ne 0`. -/
theorem normClassicalPoint_mem_rationalSubset_iff (a : Fin k → powerBoundedSubring K)
    (T : Finset (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K))
      isWeightFamily_one_weight))
    (s : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (normClassicalPoint a).val ∈ rationalSubset (powerBoundedSubring _) T s ↔
      (∀ t ∈ T, ‖evalAtPowerBoundedHom a t‖ ≤ ‖evalAtPowerBoundedHom a s‖) ∧
      evalAtPowerBoundedHom a s ≠ 0 := by
  have hmem : (normClassicalPoint a).val ∈ spa (powerBoundedSubring _) :=
    closedPolydisc_def k K ▸ (normClassicalPoint a).property
  simp only [mem_rationalSubset_iff, hmem, true_and, normClassicalPoint_vle, map_zero,
    norm_zero, norm_le_zero_iff]

/-- Distinct integral tuples give distinct canonical classical points. -/
theorem normClassicalPoint_injective :
    Function.Injective (normClassicalPoint (k := k) (K := K)) := by
  intro a b hab
  have h := classicalPoint_injective_of_isField (Field.toIsField K) (normSpaPoint K)
    (a₁ := ⟨fun i ↦ (a i : K), fun i ↦ mem_powerBoundedSubring.mp (a i).property⟩)
    (a₂ := ⟨fun i ↦ (b i : K), fun i ↦ mem_powerBoundedSubring.mp (b i).property⟩) hab
  exact funext fun i ↦ Subtype.ext (congrFun (congrArg Subtype.val h) i)

end Complete

/-- *The {lean}`K`-rational locus of the closed polydisc {lean}`closedPolydisc k K`*: the set of
{lean}`K`-rational classical points parametrised by integral tuples
$`a \colon \operatorname{Fin}(k) \to K^\circ`. -/
noncomputable def rationalPoints (k : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Set (closedPolydisc k K) :=
  Set.range (normClassicalPoint (k := k) (K := K))

/-- The range of {name}`normClassicalPoint` is {lean}`rationalPoints k K`. -/
@[simp]
theorem range_normClassicalPoint_eq_rationalPoints {k : ℕ} [CompleteSpace K] :
    Set.range (normClassicalPoint (k := k) (K := K)) = rationalPoints k K :=
  (rfl)

/-- Every {lean}`classicalPoint x a ha` lies in {lean}`rationalPoints k K`. -/
theorem classicalPoint_mem_rationalPoints {k : ℕ} [CompleteSpace K]
    (x : spa (powerBoundedSubring K)) (a : Fin k → K) (ha : ∀ i, IsPowerBounded (a i)) :
    classicalPoint x a ha ∈ rationalPoints k K := by
  rw [classicalPoint_eq_normClassicalPoint]
  exact Set.mem_range_self _

/-- Every $`x \in \operatorname{Spa}(K, K^\circ)` sweeps out the same locus
{lean}`rationalPoints k K`. -/
theorem range_classicalPoint_eq_rationalPoints {k : ℕ} [CompleteSpace K]
    (x : spa (powerBoundedSubring K)) :
    Set.range (fun a : {a : Fin k → K // ∀ i, IsPowerBounded (a i)} ↦
        classicalPoint x a.val a.property) = rationalPoints k K := by
  ext v
  simp only [rationalPoints, Set.mem_range, Subtype.exists, classicalPoint_eq_normClassicalPoint]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨_, h⟩, fun ⟨a, h⟩ ↦
    ⟨fun i ↦ (a i : K), fun i ↦ mem_powerBoundedSubring.mp (a i).property, h⟩⟩

end NormedField

section DimensionZero

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- *In dimension $`0`, every point of {lean}`closedPolydisc 0 K` is the unique classical point.* -/
theorem eq_classicalPoint_zero (x : spa (powerBoundedSubring K)) (v : closedPolydisc 0 K) :
    v = classicalPoint x Fin.elim0 (fun i ↦ i.elim0) := by
  let e := weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set K))
  have he : ∀ a : K, e.symm a = weightedC _ isWeightFamily_one_weight a := fun a ↦
    Subtype.ext (by simp [e])
  refine Subtype.ext (ext' fun f g ↦ ?_)
  rw [← e.symm_apply_apply f, ← e.symm_apply_apply g, he, he,
    closedPolydisc_vle_weightedC_iff, classicalPoint_vle, evalAtHom_weightedC,
    evalAtHom_weightedC, vle_iff_norm_le_of_mem_spa x.property]

/-- In dimension $`0`, {lean}`closedPolydisc 0 K` has at most one point. -/
instance subsingleton_closedPolydisc_zero : Subsingleton (closedPolydisc 0 K) where
  allEq v w := by
    let x : spa (powerBoundedSubring K) := ⟨_, comap_weightedC_mem_spa v⟩
    rw [eq_classicalPoint_zero x v, eq_classicalPoint_zero x w]

/-- *In dimension $`0`, the classical points exhaust {lean}`closedPolydisc 0 K`.* -/
theorem range_classicalPoint_zero_eq_univ (x : spa (powerBoundedSubring K)) :
    Set.range (fun a : {a : Fin 0 → K // ∀ i, IsPowerBounded (a i)} ↦
      classicalPoint x a.val a.property) = Set.univ := by
  ext v
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, (eq_classicalPoint_zero x v).symm⟩

end DimensionZero

end TauCeti.ValuationSpectrum
