/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# The real points of a conjugate-linear involution

A *conjugation* of a complex vector space $`V` is a conjugate-linear map $`K : V \to V` with
$`K \circ K = id`, that is, a {lean}`starRingEnd ℂ`-semilinear self-map that is involutive. Its
*real points* are the vectors it fixes. They form a real subspace {forward}`TauCeti.realPoints` of
$`K`, and the main theorem of this file is that $`V` is the complexification of that subspace: the
canonical map

$`\mathbb{C} \otimes_{\mathbb{R}} \operatorname{realPoints}(K) \to V`,
$`c \otimes w \mapsto c \cdot w`

is a $`\mathbb{C}`-linear isomorphism. Conversely a complexification
$`\mathbb{C} \otimes_{\mathbb{R}} W` carries the conjugation
$`c \otimes w \mapsto \operatorname{conj}(c) \otimes w` ({forward}`TauCeti.tmulConj`), whose real
points are the image of $`W`. So each of the two constructions produces the other: a conjugation on
$`V` presents $`V` as a complexification, and a complexification carries a conjugation. That is what
makes conjugations the tool for realizing an object over $`\mathbb{R}`.

The canonical {forward}`TauCeti.realPointsEquiv` intertwines {forward}`TauCeti.tmulConj` with the
original conjugation $`K`. For a chosen presentation a $`\mathbb{C}`-linear isomorphism from
$`\mathbb{C} \otimes_{\mathbb{R}} W` to $`V`, {forward}`LinearEquiv.conjugationOfComplexification`
transports the existing tensor conjugation through that equivalence. Its exact fixed locus is the
image of the real inclusion. The equivariant application is
{name (scope := "TauCeti.RepresentationTheory.RealForm")}`Representation.IsRealForm.exists_isRealStructure`,
downstream in {module -checked}`TauCeti.RepresentationTheory.RealForm`.

Everything is stated for an arbitrary $`V`; no finite-dimensionality is used anywhere.

## Main definitions

* {forward}`TauCeti.realPoints`: the real points of a conjugate-linear map, as a a {name}`Submodule`
  of $`V` over ℝ.
* {forward}`TauCeti.conjRealPart` and {forward}`TauCeti.conjImaginaryPart`: the two parts a vector
  decomposes into, real points once $`K` is involutive; {forward}`TauCeti.conjRealPart_def` and
  {forward}`TauCeti.conjImaginaryPart_def` are their defining formulas.
* {forward}`TauCeti.realPointsLift`: the canonical $`\mathbb{C}`-linear map
  from $`\mathbb{C} \otimes_{\mathbb{R}} \operatorname{realPoints}(K)` to $`V`.
* {forward}`TauCeti.realPointsEquiv`: that map as a $`\mathbb{C}`-linear isomorphism, for involutive
  $`K`.
* {forward}`TauCeti.tmulConj`: the conjugation
  $`c \otimes w \mapsto \operatorname{conj}(c) \otimes w` of a complexification
  $`\mathbb{C} \otimes_{\mathbb{R}} W`.
* {forward}`TauCeti.realPart` and {forward}`TauCeti.imaginaryPart`: the two real coordinates of a
  vector of a complexification, bundled as {forward}`TauCeti.complexificationLinearEquivProd`;
  {forward}`TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart` reassembles it, and
  {forward}`TauCeti.complexification_ext` says the two coordinates determine the vector.
* {forward}`TauCeti.complexificationRealPointsEquiv`: the real-linear isomorphism
  $`w \mapsto 1 \otimes w` of $`W` with the real points of {forward}`TauCeti.tmulConj` for $`W`,
  with inverse {forward}`TauCeti.realPart`.
* {forward}`LinearEquiv.conjugationOfComplexification`: the tensor conjugation transported through a
  complexification equivalence a $`\mathbb{C}`-linear isomorphism from
  $`\mathbb{C} \otimes_{\mathbb{R}} W` to $`V`.

## Main statements

* {forward}`TauCeti.conjRealPart_add_I_smul_conjImaginaryPart`: the decomposition
  $`v = \operatorname{conjRealPart}(K, v) + I \cdot \operatorname{conjImaginaryPart}(K, v)`, which
  holds for every conjugate-linear $`K`. When $`K` is involutive both parts lie in
  {forward}`TauCeti.realPoints` of $`K`, and the decomposition then makes
  {forward}`TauCeti.realPointsLift` surjective.
* {forward}`TauCeti.realPointsLift_injective`, {forward}`TauCeti.realPointsLift_surjective` and
  {forward}`TauCeti.realPointsEquiv`: *a complex vector space is the complexification of the real
  points of any conjugation on it.*
* {forward}`TauCeti.span_realPoints_eq_top`: the real points of an involutive conjugation span $`V`
  over $`\mathbb{C}`, so an identity between $`\mathbb{C}`-linear or $`\mathbb{C}`-bilinear maps may
  be checked on real vectors alone.
* {forward}`Function.Involutive.comp_eq_comp_iff_mapsTo_realPoints`: a $`\mathbb{C}`-linear map from
  a space with an involutive conjugation to one with an arbitrary conjugate-linear map intertwines
  the two exactly when it carries the real points of the first into those of the second, so
  commuting with the two conjugations may be checked on real points.
* {forward}`TauCeti.finrank_realPoints`: the real points of a conjugation have
  {name}`Module.finrank` over $`\mathbb{R}` equal to {name}`Module.finrank` of $`V` over ℂ. If $`V`
  is infinite-dimensional, both sides are $`0`, so this says nothing about the cardinal
  {name}`Module.rank`.
* {forward}`TauCeti.exists_one_tmul_add_I_tmul`: every element of
  $`\mathbb{C} \otimes_{\mathbb{R}} W` is $`1 \otimes w_1 + I \otimes w_2`; this is what makes the
  lift injective.
* {forward}`LinearMap.liftBaseChange_complex_injective_of_conj`: more generally, an injective
  real-linear map whose values a conjugate-linear map fixes induces an injective map on the
  complexification, for any real structure compatible with the complex one.
* {forward}`TauCeti.tmulConj_involutive`, {forward}`TauCeti.tmulConj_tmul`,
  {forward}`TauCeti.tmulConj_eq_self_iff` and
  {forward}`TauCeti.tmulConj_eq_self_iff_imaginaryPart_eq_zero`: the conjugation of a
  complexification and its real points, as the image of $`W` and as the vectors with vanishing
  imaginary part.
* {forward}`TauCeti.realPointsEquiv_tmulConj` and
  {forward}`TauCeti.conjugationOfComplexification_realPointsEquiv`: the canonical real-descent
  equivalence identifies tensor conjugation with $`K`.
* {forward}`TauCeti.tmulConj_baseChange`: that conjugation commutes with every base-changed map,
  which is what makes it equivariant for a base-changed action.
* {forward}`LinearMap.map_real_smul` and {forward}`LinearMap.map_ofReal_smul`: a conjugate-linear
  map is real-linear.
* {forward}`LinearEquiv.conjugationOfComplexification_apply_apply`: the transported conjugation
  sends $`e(u)` to $`e(\operatorname{tmulConj}(W, u))`.
* {forward}`LinearEquiv.conjugationOfComplexification_eq_self_iff`,
  {forward}`LinearEquiv.conjugationOfComplexification_unique` and
  {forward}`LinearEquiv.conjugationOfComplexification_natural`: the transported conjugation fixes
  exactly the image of the real inclusion; a conjugate-linear map that fixes that image pointwise is
  the transported conjugation, with no condition on its other fixed vectors; and the transported
  conjugation commutes with complex-linear maps carrying the image of one real inclusion into
  another.

## Implementation notes

A conjugation is carried here as the two unbundled hypotheses $`K`, a
{lean}`starRingEnd ℂ`-semilinear map from $`V` to $`V` and {forward_lean}`Function.Involutive K`,
rather than as a bundled structure.
{name (scope := "TauCeti.Geometry.Hodge.Conjugation")}`TauCeti.Hodge.Conjugation` already bundles
exactly this data, but it lives downstream in the TauCeti/Geometry/Hodge directory, so bundling here
would either duplicate it or invert the dependency between {module -checked}`TauCeti.LinearAlgebra`
and {module -checked}`TauCeti.Geometry`; a
{name (scope := "TauCeti.Geometry.Hodge.Conjugation")}`TauCeti.Hodge.Conjugation` supplies the
hypotheses below from its two fields. For the same reason {forward}`TauCeti.realPoints` asks only
for the semilinear map: forming the subspace needs no involutivity, and neither do
{forward}`TauCeti.coe_realPoints`, the injectivity of {forward}`TauCeti.realPointsLift`, or the
forward direction of {forward}`Function.Involutive.comp_eq_comp_iff_mapsTo_realPoints` (an
intertwiner carries real points to real points). Recovering $`V` from the real points does need it:
involutivity of $`K` is what makes them recover $`V`, both as their complexification
({forward}`TauCeti.realPointsEquiv`) and as their $`\mathbb{C}`-span
({forward}`TauCeti.span_realPoints_eq_top`), and so what lets preservation of real points detect
intertwiners (the reverse direction of the criterion, where only the source conjugation need be
involutive).

Mathlib's {name}`realPart`/{name}`imaginaryPart` decomposition of a star module over $`\mathbb{C}`
is the same mathematics, but it reads the conjugation off the {name}`Star` _instance_ on $`V`:
{name}`selfAdjoint.submodule` and {name}`realPart` both ask for {name}`StarAddMonoid` and
{name}`StarModule` instances on $`V` over $`\mathbb{C}`, and {name}`StarAddMonoid` already carries
involutivity. Here
the conjugation is instead a term $`K` that {forward}`TauCeti.realPoints` and
{forward}`TauCeti.conjRealPart` are indexed by, because one $`V` carries many conjugations and
{forward}`TauCeti.realPoints` is wanted before $`K` is known to be involutive --
{forward}`TauCeti.realPointsLift` is injective for every conjugate-linear $`K`. So the
instance-borne spelling is not available here, and a
{name (scope := "TauCeti.Geometry.Hodge.Conjugation")}`TauCeti.Hodge.Conjugation`, or a
{name (scope := "TauCeti.RepresentationTheory.RealForm")}`Representation.IsRealStructure`, hands its
conjugation over as a field rather than as an instance.

No definition here exposes its body: {forward}`TauCeti.mem_realPoints`,
{forward}`TauCeti.coe_realPoints`, {forward}`TauCeti.conjRealPart_def`,
{forward}`TauCeti.conjImaginaryPart_def`, {forward}`TauCeti.realPointsLift_tmul`,
{forward}`TauCeti.realPointsEquiv_tmul`, {forward}`TauCeti.realPointsEquiv_symm_apply`,
{forward}`TauCeti.tmulConj_tmul`, {forward}`TauCeti.coe_tmulConj`, {forward}`TauCeti.realPart_tmul`,
{forward}`TauCeti.imaginaryPart_tmul`, {forward}`TauCeti.complexificationLinearEquivProd_apply`,
{forward}`TauCeti.complexificationLinearEquivProd_symm_apply` and
{forward}`LinearEquiv.conjugationOfComplexification_apply` are the characterizations a consumer
works from.

The real scalar structure on $`V` is Mathlib's {name}`Module.complexToReal`, the one the
{name}`Module` instance of $`V` over ℂ induces, so $`r \cdot v` and $`(r : \mathbb{C}) \cdot v` are
definitionally equal and no scalar tower hypothesis is carried. The injectivity argument
{forward}`LinearMap.liftBaseChange_complex_injective_of_conj` is the exception: it takes an
arbitrary real structure with {name}`IsScalarTower` for ℝ, ℂ and $`E`, so that it also serves spaces
such as {forward_lean}`Matrix n n ℂ` whose real structure is not syntactically
{name}`Module.complexToReal`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, GTM 42 (1977), §13.2, where the
  conjugation attached to an invariant form realizes a representation over $`\mathbb{R}`.
-/

public section

open scoped TensorProduct

open Module (finrank)

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### The real points of a conjugate-linear map -/

/-- The *real points* of a conjugate-linear map $`K : V \to V`: the vectors {lean}`K` fixes. They
form a subspace over $`\mathbb{R}` but not over $`\mathbb{C}`, since
$`K(c \cdot v) = \operatorname{conj}(c) \cdot K(v)`. -/
def realPoints (K : V →ₛₗ[starRingEnd ℂ] V) : Submodule ℝ V where
  carrier := {v | K v = v}
  add_mem' {v w} (hv : K v = v) (hw : K w = w) := by
    rw [Set.mem_ofPred_eq, map_add, hv, hw]
  zero_mem' := map_zero K
  smul_mem' r v (hv : K v = v) := by
    -- `Complex.coe_smul` turns the `ℝ`-action of `Module.complexToReal` into the `ℂ`-action, the
    -- one the semilinearity of `K` speaks about.
    rw [Set.mem_ofPred_eq, ← Complex.coe_smul r, map_smulₛₗ, Complex.conj_ofReal, hv]

@[simp]
theorem mem_realPoints {K : V →ₛₗ[starRingEnd ℂ] V} {v : V} :
    v ∈ realPoints K ↔ K v = v :=
  (Iff.rfl)

/-- The real points of {lean}`K`, as a set, are Mathlib's fixed points of {lean}`K`. Rewriting by
this lemma connects {name}`TauCeti.realPoints` to the {name}`Function.fixedPoints` API, such as
{name}`Function.Semiconj.mapsTo_fixedPoints`. -/
theorem coe_realPoints (K : V →ₛₗ[starRingEnd ℂ] V) :
    (realPoints K : Set V) = Function.fixedPoints K :=
  Set.ext fun _ ↦ mem_realPoints.trans Function.mem_fixedPoints_iff.symm

variable {K : V →ₛₗ[starRingEnd ℂ] V}

/-- {lean}`K` fixes each of its real points. As a simp lemma it removes {lean}`K` from a real point,
so {tactic}`simp` reaches the same normal form whether it first rewrites by
{forward}`TauCeti.realPointsEquiv_tmulConj` or by {forward}`TauCeti.tmulConj_tmul`. -/
@[simp]
theorem map_coe_realPoints (w : realPoints K) : K w = w :=
  mem_realPoints.mp w.property

private theorem add_conj_mem_realPoints (hK : Function.Involutive K) (v : V) :
    v + K v ∈ realPoints K := by
  rw [mem_realPoints, map_add, hK v, add_comm]

private theorem I_smul_conj_sub_mem_realPoints (hK : Function.Involutive K) (v : V) :
    Complex.I • (K v - v) ∈ realPoints K := by
  rw [mem_realPoints, map_smulₛₗ, map_sub, hK v, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

variable (K) in
/-- The *real part* of {lean}`v` relative to a conjugate-linear map: the vector
$`\frac{1}{2}(v + K(v))`, a real point once {lean}`K` is involutive
({forward}`TauCeti.conjRealPart_mem`). -/
noncomputable def conjRealPart (v : V) : V := (2⁻¹ : ℝ) • (v + K v)

variable (K) in
/-- The *imaginary part* of {lean}`v` relative to a conjugate-linear map: the vector
$`\frac{1}{2} I \cdot (K(v) - v)`, the coefficient of $`I` in
{forward}`TauCeti.conjRealPart_add_I_smul_conjImaginaryPart`. -/
noncomputable def conjImaginaryPart (v : V) : V := (2⁻¹ : ℝ) • (Complex.I • (K v - v))

/-- The defining formula for the real part, the body of {name}`TauCeti.conjRealPart` not being
exposed. -/
theorem conjRealPart_def (v : V) : conjRealPart K v = (2⁻¹ : ℝ) • (v + K v) := (rfl)

/-- The defining formula for the imaginary part, the body of {name}`TauCeti.conjImaginaryPart` not
being exposed. -/
theorem conjImaginaryPart_def (v : V) :
    conjImaginaryPart K v = (2⁻¹ : ℝ) • (Complex.I • (K v - v)) := (rfl)

theorem conjRealPart_mem (hK : Function.Involutive K) (v : V) : conjRealPart K v ∈ realPoints K :=
  Submodule.smul_mem _ _ (add_conj_mem_realPoints hK v)

theorem conjImaginaryPart_mem (hK : Function.Involutive K) (v : V) :
    conjImaginaryPart K v ∈ realPoints K :=
  Submodule.smul_mem _ _ (I_smul_conj_sub_mem_realPoints hK v)

/-- A real point is its own real part. -/
@[simp]
theorem conjRealPart_of_mem {v : V} (hv : v ∈ realPoints K) : conjRealPart K v = v := by
  rw [conjRealPart_def, mem_realPoints.mp hv]
  module

/-- A real point has vanishing imaginary part. -/
@[simp]
theorem conjImaginaryPart_of_mem {v : V} (hv : v ∈ realPoints K) : conjImaginaryPart K v = 0 := by
  rw [mem_realPoints] at hv
  rw [conjImaginaryPart_def, hv, sub_self, smul_zero, smul_zero]

/-- *The decomposition into real points*: every vector is its real part plus $`I` times its
imaginary part. Once {lean}`K` is involutive both summands lie in {lean}`TauCeti.realPoints K`, so
this is what exhibits {lean}`V` as the complexification of that subspace. -/
theorem conjRealPart_add_I_smul_conjImaginaryPart (v : V) :
    conjRealPart K v + Complex.I • conjImaginaryPart K v = v := by
  -- `I • c • I • x = -(c • x)` is the only step beyond linear arithmetic.
  rw [conjRealPart_def, conjImaginaryPart_def, Complex.I_smul_smul_I_smul]
  module

/-- *The real points of a conjugation span the whole space over $`\mathbb{C}`.* Every vector is a
complex combination of the two real points it decomposes into, so an identity between
$`\mathbb{C}`-linear or $`\mathbb{C}`-bilinear maps may be checked on real vectors alone. -/
theorem span_realPoints_eq_top (hK : Function.Involutive K) :
    Submodule.span ℂ (realPoints K : Set V) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← conjRealPart_add_I_smul_conjImaginaryPart (K := K) v]
  exact Submodule.add_mem _ (Submodule.subset_span (conjRealPart_mem hK v))
    (Submodule.smul_mem _ _ (Submodule.subset_span (conjImaginaryPart_mem hK v)))

/-- *Preservation of real points detects intertwiners.* For an involutive conjugation {lean}`K` of
{lean}`V` and an arbitrary conjugate-linear map {lean}`K'` of {lean}`V'`, a $`\mathbb{C}`-linear map
{lean}`A : V →ₗ[ℂ] V'` satisfies {lean}`K' ∘ₛₗ A = A ∘ₛₗ K` exactly when it carries the real points
of {lean}`K` into those of {lean}`K'`. Only the source conjugation is assumed involutive. To prove
that {lean}`A` commutes with the two conjugations, apply {name}`Iff.mpr` and check that {lean}`A`
sends each real point of {lean}`K` to a real point of {lean}`K'`. When {lean}`K` is not involutive,
the forward direction still holds: rewrite by {name}`TauCeti.coe_realPoints` and use Mathlib's
{name}`Function.Semiconj.mapsTo_fixedPoints`. -/
theorem _root_.Function.Involutive.comp_eq_comp_iff_mapsTo_realPoints {V' : Type*}
    [AddCommGroup V'] [Module ℂ V'] {K' : V' →ₛₗ[starRingEnd ℂ] V'} (hK : Function.Involutive K)
    (A : V →ₗ[ℂ] V') :
    K' ∘ₛₗ A = A ∘ₛₗ K ↔ Set.MapsTo A (realPoints K : Set V) (realPoints K' : Set V') := by
  refine ⟨fun h ↦ ?_, fun hA ↦ ?_⟩
  · rw [coe_realPoints, coe_realPoints]
    exact Function.Semiconj.mapsTo_fixedPoints fun v ↦ by
      simpa only [LinearMap.comp_apply] using (LinearMap.congr_fun h v).symm
  -- both sides are conjugate-linear and agree on the real points of `K`, which span `V` over `ℂ`
  -- because `K` is involutive
  refine LinearMap.ext_on (span_realPoints_eq_top hK) fun v hv ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_realPoints.mp (hA hv),
    mem_realPoints.mp hv]

/-! ### A complexification splits along $`1` and $`I` -/

/-- *Every element of $`\mathbb{C} \otimes_{\mathbb{R}} W` is $`1 \otimes w_1 + I \otimes w_2`*:
writing a complex scalar as $`x + y \cdot I` with $`x, y : \mathbb{R}` moves its two real
coordinates into the second factor. This is the splitting
$`\mathbb{C} \otimes_{\mathbb{R}} W \cong W \oplus I \cdot W` in the form the injectivity argument
below uses it. -/
theorem exists_one_tmul_add_I_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] (u : ℂ ⊗[ℝ] W) :
    ∃ w₁ w₂ : W, u = 1 ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂ := by
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left Complex.basisOneI u
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, Complex.coe_basisOneI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### Real-linear maps into the real points -/

section LiftBaseChange

variable {E W : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup W] [Module ℝ W]

/-- *Vectors fixed by a conjugate-linear map complexify injectively.* If a conjugate-linear
{lean}`K` fixes every value of an injective real-linear map $`f : W \to E`, then the induced map
$`\mathbb{C} \otimes_{\mathbb{R}} W \to E`, $`c \otimes w \mapsto c \cdot f(w)`, is injective:
applying {lean}`K` to a relation $`f w_1 + I \cdot f w_2 = 0` flips the sign of its $`I`-component,
so adding the two relations kills $`f w_2` and leaves $`2 \cdot f w_1 = 0`.

The real structure on {lean}`E` is an arbitrary one compatible with the complex structure
({lean}`IsScalarTower ℝ ℂ E`), so this also applies to spaces such as {forward_lean}`Matrix n n ℂ`
whose real structure is not syntactically {name}`Module.complexToReal`. -/
theorem _root_.LinearMap.liftBaseChange_complex_injective_of_conj (f : W →ₗ[ℝ] E)
    {K : E →ₛₗ[starRingEnd ℂ] E} (hf : Function.Injective f) (hK : ∀ w, K (f w) = f w) :
    Function.Injective (f.liftBaseChange ℂ) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨w₁, w₂, rfl⟩ := exists_one_tmul_add_I_tmul u
  have h : f w₁ + Complex.I • f w₂ = 0 := by simpa using hu
  have hconj : f w₁ + (-Complex.I) • f w₂ = 0 := by simpa [hK] using congrArg K h
  have h₁ : f w₁ = 0 := by
    have h2 : (2 : ℂ) • f w₁ = 0 := by linear_combination (norm := module) h + hconj
    simpa using h2
  have h₂ : f w₂ = 0 := by simpa [h₁] using h
  rw [hf (h₁.trans (map_zero f).symm), hf (h₂.trans (map_zero f).symm)]
  simp

end LiftBaseChange

/-- A conjugate-linear map is real-linear, for any real structures compatible with the complex
ones. -/
@[simp]
theorem _root_.LinearMap.map_real_smul {E F : Type*} [AddCommMonoid E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [AddCommMonoid F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    (K : E →ₛₗ[starRingEnd ℂ] F) (r : ℝ) (x : E) : K (r • x) = r • K x := by
  rw [← algebraMap_smul ℂ r x, K.map_smulₛₗ, ← algebraMap_smul ℂ r (K x), Complex.coe_algebraMap,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

/-- A conjugate-linear map sends a real multiple $`(r : \mathbb{C}) \cdot x` to the same real
multiple. -/
theorem _root_.LinearMap.map_ofReal_smul {E F : Type*} [AddCommMonoid E] [Module ℂ E]
    [AddCommMonoid F] [Module ℂ F] (K : E →ₛₗ[starRingEnd ℂ] F) (r : ℝ) (x : E) :
    K ((r : ℂ) • x) = (r : ℂ) • K x := by
  rw [K.map_smulₛₗ, Complex.conj_ofReal]

/-! ### The complexification of the real points -/

variable (K) in
/-- The canonical $`\mathbb{C}`-linear map from the complexification of the real points,
$`c \otimes w \mapsto c \cdot w`. It is {name}`LinearMap.liftBaseChange` applied to the inclusion of
the real points. {forward}`TauCeti.realPointsEquiv` upgrades it to an isomorphism when {lean}`K` is
involutive. -/
noncomputable def realPointsLift : ℂ ⊗[ℝ] realPoints K →ₗ[ℂ] V :=
  (realPoints K).subtype.liftBaseChange ℂ

@[simp]
theorem realPointsLift_tmul (c : ℂ) (w : realPoints K) :
    realPointsLift K (c ⊗ₜ[ℝ] w) = c • (w : V) :=
  (rfl)

/-- The lift is surjective once {lean}`K` is involutive: its image is the complex span of the real
points, which is all of {lean}`V` ({name}`TauCeti.span_realPoints_eq_top`). -/
theorem realPointsLift_surjective (hK : Function.Involutive K) :
    Function.Surjective (realPointsLift K) := by
  rw [← LinearMap.range_eq_top, realPointsLift, LinearMap.range_liftBaseChange,
    Submodule.range_subtype]
  exact span_realPoints_eq_top hK

/-- The lift is injective for *any* conjugate-linear {lean}`K`: only its surjectivity uses that
{lean}`K` is involutive. This is {name}`LinearMap.liftBaseChange_complex_injective_of_conj` for the
inclusion of the real points. -/
theorem realPointsLift_injective : Function.Injective (realPointsLift K) :=
  (realPoints K).subtype.liftBaseChange_complex_injective_of_conj Subtype.val_injective
    fun w ↦ w.property

/-- *A complex vector space is the complexification of the real points of any conjugation on
it.*  The isomorphism is $`c \otimes w \mapsto c \cdot w`; surjectivity is the decomposition
{name}`TauCeti.conjRealPart_add_I_smul_conjImaginaryPart`, and injectivity is that a relation
$`w_1 + I \cdot w_2 = 0` between real points is killed by adding and subtracting its conjugate. -/
noncomputable def realPointsEquiv (hK : Function.Involutive K) :
    ℂ ⊗[ℝ] realPoints K ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (realPointsLift K)
    ⟨realPointsLift_injective, realPointsLift_surjective hK⟩

/-- The isomorphism sends {lean}`c ⊗ₜ[ℝ] w` to $`c \cdot w`. -/
@[simp]
theorem realPointsEquiv_tmul (hK : Function.Involutive K) (c : ℂ) (w : realPoints K) :
    realPointsEquiv hK (c ⊗ₜ[ℝ] w) = c • (w : V) :=
  realPointsLift_tmul c w

/-- The inverse of the isomorphism is the decomposition into real and imaginary parts:
$`v \mapsto 1 \otimes \operatorname{conjRealPart}(K, v) + I \otimes \operatorname{conjImaginaryPart}(K, v)`.
-/
@[simp]
theorem realPointsEquiv_symm_apply (hK : Function.Involutive K) (v : V) :
    (realPointsEquiv hK).symm v =
      1 ⊗ₜ[ℝ] (⟨conjRealPart K v, conjRealPart_mem hK v⟩ : realPoints K) +
        Complex.I ⊗ₜ[ℝ] (⟨conjImaginaryPart K v, conjImaginaryPart_mem hK v⟩ : realPoints K) := by
  rw [LinearEquiv.symm_apply_eq, map_add, realPointsEquiv_tmul, realPointsEquiv_tmul, one_smul]
  exact (conjRealPart_add_I_smul_conjImaginaryPart v).symm

/-- *The real points of a conjugation have real {name}`Module.finrank` equal to the complex
{name}`Module.finrank` of {lean}`V`*, because {lean}`V` is their complexification and base change
does not change {name}`Module.finrank`. No finiteness is assumed: in the infinite-dimensional case
both sides are the junk value $`0`. -/
theorem finrank_realPoints (hK : Function.Involutive K) :
    finrank ℝ (realPoints K) = finrank ℂ V := by
  rw [← (realPointsEquiv hK).finrank_eq, Module.finrank_baseChange]

/-! ### The conjugation of a complexification -/

section Complexification

variable (W : Type*) [AddCommGroup W] [Module ℝ W]

/-- The *conjugation of a complexification*:
$`c \otimes w \mapsto \operatorname{conj}(c) \otimes w`, conjugate-linear because conjugation is
$`\mathbb{R}`-linear and multiplicative on $`\mathbb{C}`. The underlying $`\mathbb{R}`-linear map is
{lean}`LinearMap.rTensor W Complex.conjAe.toLinearMap`. This is the construction converse to
{name}`TauCeti.realPointsEquiv`: it turns a presentation of a space as a complexification into a
conjugation on it. -/
noncomputable def tmulConj : (ℂ ⊗[ℝ] W) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℝ] W) :=
  (LinearMap.id : W →ₗ[ℝ] W).baseChangeₛₗ (τ := starRingEnd ℂ) fun r ↦ Complex.conj_ofReal r

/-- The conjugation of a complexification conjugates the scalar and leaves the vector alone. -/
@[simp]
theorem tmulConj_tmul (c : ℂ) (w : W) :
    tmulConj W (c ⊗ₜ[ℝ] w) = (starRingEnd ℂ) c ⊗ₜ[ℝ] w :=
  LinearMap.baseChangeₛₗ_tmul ..

/-- The underlying function of the conjugation of a complexification is {name}`LinearMap.rTensor` of
complex conjugation: it acts on the scalar factor alone. -/
theorem coe_tmulConj : ⇑(tmulConj W) = Complex.conjAe.toLinearMap.rTensor W := by
  rw [tmulConj, LinearMap.coe_baseChangeₛₗ Complex.conjAe.toLinearMap fun _ ↦ rfl,
    LinearMap.rTensor_def]

/-- Conjugating twice is the identity, in the applied form {tactic}`simp` can use.  The proof is an
induction on the tensor, run off the characterization {name}`TauCeti.tmulConj_tmul` rather than the
unexposed body. -/
@[simp]
theorem tmulConj_tmulConj (u : ℂ ⊗[ℝ] W) : tmulConj W (tmulConj W u) = u := by
  induction u with
  | tmul c w => simp
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- The conjugation of a complexification is involutive, so it is a conjugation in the sense of
this file. -/
theorem tmulConj_involutive : Function.Involutive (tmulConj W) :=
  tmulConj_tmulConj W

/-- The real-linear retraction $`c \otimes w \mapsto \operatorname{re}(c) \cdot w` of
$`w \mapsto 1 \otimes w`. -/
noncomputable def realPart : ℂ ⊗[ℝ] W →ₗ[ℝ] W :=
  TensorProduct.lid ℝ W ∘ₗ Complex.reLm.rTensor W

/-- The real part of a pure tensor is its real scalar part acting on the vector. -/
@[simp]
theorem realPart_tmul (c : ℂ) (w : W) : realPart W (c ⊗ₜ[ℝ] w) = c.re • w := by
  simp [realPart]

/-- The real part of a real vector embedded in its complexification is that vector. -/
theorem realPart_one_tmul (w : W) : realPart W (1 ⊗ₜ[ℝ] w) = w := by
  simp

/-- The real-linear map $`c \otimes w \mapsto \operatorname{im}(c) \cdot w`, reading off the
coefficient of $`I` in the splitting $`\mathbb{C} \otimes_{\mathbb{R}} W \cong W \oplus I \cdot W`.
-/
noncomputable def imaginaryPart : ℂ ⊗[ℝ] W →ₗ[ℝ] W :=
  TensorProduct.lid ℝ W ∘ₗ Complex.imLm.rTensor W

/-- The imaginary part of a pure tensor is its imaginary scalar part acting on the vector. -/
@[simp]
theorem imaginaryPart_tmul (c : ℂ) (w : W) : imaginaryPart W (c ⊗ₜ[ℝ] w) = c.im • w := by
  simp [imaginaryPart]

/-- *Every element of $`\mathbb{C} \otimes_{\mathbb{R}} W` is
{lean}`1 ⊗ₜ[ℝ] realPart W u + Complex.I ⊗ₜ[ℝ] imaginaryPart W u`.* -/
@[simp]
theorem one_tmul_realPart_add_I_tmul_imaginaryPart (u : ℂ ⊗[ℝ] W) :
    1 ⊗ₜ[ℝ] realPart W u + Complex.I ⊗ₜ[ℝ] imaginaryPart W u = u := by
  obtain ⟨w₁, w₂, rfl⟩ := exists_one_tmul_add_I_tmul u
  simp

variable {W} in
/-- *Extensionality in a complexification*: a vector of $`\mathbb{C} \otimes_{\mathbb{R}} W` is
determined by its real and imaginary parts. -/
theorem complexification_ext {u v : ℂ ⊗[ℝ] W} (hre : realPart W u = realPart W v)
    (him : imaginaryPart W u = imaginaryPart W v) : u = v := by
  rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W u,
    ← one_tmul_realPart_add_I_tmul_imaginaryPart W v, hre, him]

variable {W} in
/-- Two vectors of $`\mathbb{C} \otimes_{\mathbb{R}} W` are equal exactly when their real and
imaginary parts are. -/
theorem complexification_ext_iff {u v : ℂ ⊗[ℝ] W} :
    u = v ↔ realPart W u = realPart W v ∧ imaginaryPart W u = imaginaryPart W v :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun h ↦ complexification_ext h.1 h.2⟩

/-- The two real coordinates of $`1 \otimes w_1 + I \otimes w_2` are {lean}`w₁` and {lean}`w₂`. -/
@[simp]
theorem one_tmul_add_I_tmul_inj {w₁ w₂ w₁' w₂' : W} :
    1 ⊗ₜ[ℝ] w₁ + Complex.I ⊗ₜ[ℝ] w₂ = 1 ⊗ₜ[ℝ] w₁' + Complex.I ⊗ₜ[ℝ] w₂' ↔
      w₁ = w₁' ∧ w₂ = w₂' := by
  simp [complexification_ext_iff]

/-- Multiplication by a complex scalar {lean}`c` in the real coordinates of a complexification:
{lean}`c • (1 ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) = 1 ⊗ₜ[ℝ] (c.re • v - c.im • w) + Complex.I ⊗ₜ[ℝ] (c.re • w + c.im • v)`.
-/
theorem smul_one_tmul_add_I_tmul (c : ℂ) (v w : W) :
    c • (1 ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) =
      1 ⊗ₜ[ℝ] (c.re • v - c.im • w) + Complex.I ⊗ₜ[ℝ] (c.re • w + c.im • v) := by
  conv_lhs => rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W (c • _)]
  simp [TensorProduct.smul_tmul', sub_eq_add_neg, add_comm]

/-- {lean}`Complex.I • (1 ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) = 1 ⊗ₜ[ℝ] (-w) + Complex.I ⊗ₜ[ℝ] v` in a
complexification. -/
theorem I_smul_one_tmul_add_I_tmul (v w : W) :
    Complex.I • (1 ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) = 1 ⊗ₜ[ℝ] (-w) + Complex.I ⊗ₜ[ℝ] v := by
  rw [smul_one_tmul_add_I_tmul]
  simp

/-- The real part of $`c \cdot u` is
$`re(c) \cdot \operatorname{realPart}(W, u) - im c \cdot \operatorname{imaginaryPart}(W, u)`. -/
@[simp]
theorem realPart_smul (c : ℂ) (u : ℂ ⊗[ℝ] W) :
    realPart W (c • u) = c.re • realPart W u - c.im • imaginaryPart W u := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u
  simp [TensorProduct.smul_tmul', sub_eq_add_neg]

/-- The imaginary part of $`c \cdot u` is
$`re(c) \cdot \operatorname{imaginaryPart}(W, u) + im c \cdot \operatorname{realPart}(W, u)`. -/
@[simp]
theorem imaginaryPart_smul (c : ℂ) (u : ℂ ⊗[ℝ] W) :
    imaginaryPart W (c • u) = c.re • imaginaryPart W u + c.im • realPart W u := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u
  simp [TensorProduct.smul_tmul', add_comm]

/-- Real-linear isomorphism {lean}`ℂ ⊗[ℝ] W ≃ₗ[ℝ] W × W` given by {lean}`(realPart, imaginaryPart)`.
-/
noncomputable def complexificationLinearEquivProd : ℂ ⊗[ℝ] W ≃ₗ[ℝ] W × W where
  toFun u := (realPart W u, imaginaryPart W u)
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp
  invFun p := 1 ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2
  left_inv := one_tmul_realPart_add_I_tmul_imaginaryPart W
  right_inv p := by ext <;> simp

variable {W}

@[simp] theorem complexificationLinearEquivProd_apply (u : ℂ ⊗[ℝ] W) :
    complexificationLinearEquivProd W u = (realPart W u, imaginaryPart W u) := (rfl)

@[simp] theorem complexificationLinearEquivProd_symm_apply (p : W × W) :
    (complexificationLinearEquivProd W).symm p = 1 ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2 := (rfl)

/-- Complex conjugation preserves the real part of $`u : \mathbb{C} \otimes_{\mathbb{R}} W`. -/
@[simp] theorem realPart_tmulConj (u : ℂ ⊗[ℝ] W) : realPart W (tmulConj W u) = realPart W u := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u; simp [TensorProduct.neg_tmul]

/-- Complex conjugation negates the imaginary part of $`u : \mathbb{C} \otimes_{\mathbb{R}} W`. -/
@[simp] theorem imaginaryPart_tmulConj (u : ℂ ⊗[ℝ] W) :
    imaginaryPart W (tmulConj W u) = -imaginaryPart W u := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u; simp [TensorProduct.neg_tmul]

/-- Coordinate decomposition of {lean}`tmulConj W u` into
{lean}`1 ⊗ₜ[ℝ] realPart W u - Complex.I ⊗ₜ[ℝ] imaginaryPart W u`. -/
theorem tmulConj_eq_one_tmul_sub_I_tmul (u : ℂ ⊗[ℝ] W) :
    tmulConj W u = 1 ⊗ₜ[ℝ] realPart W u - Complex.I ⊗ₜ[ℝ] imaginaryPart W u := by
  simpa [sub_eq_add_neg, TensorProduct.tmul_neg] using
    (one_tmul_realPart_add_I_tmul_imaginaryPart W (tmulConj W u)).symm

variable (W) in
/-- The conjugation of a complexification fixes exactly the vectors with vanishing imaginary part,
like complex conjugation on $`\mathbb{C}` ({name}`Complex.conj_eq_iff_im`). {tactic}`simp` rewrites
the equation {lean}`tmulConj W u = u` to {lean}`imaginaryPart W u = 0` by this lemma. Membership
{lean}`u ∈ realPoints (tmulConj W)` simplifies in two steps: {name}`TauCeti.mem_realPoints` first
turns it into that equation, and this lemma then turns the equation into
{lean}`imaginaryPart W u = 0`, so the lemma is stated on the equation. It is a pre-simp lemma
({attr}`simp↓`), so it fires before {tactic}`simp` rewrites {lean}`u`; otherwise
{forward}`TauCeti.tmulConj_baseChange` would first move the conjugation inside a base change
{lean}`u`, and this lemma would no longer match. -/
@[simp↓]
theorem tmulConj_eq_self_iff_imaginaryPart_eq_zero (u : ℂ ⊗[ℝ] W) :
    tmulConj W u = u ↔ imaginaryPart W u = 0 := by
  -- conjugation keeps the real part and negates the imaginary part
  rw [complexification_ext_iff, realPart_tmulConj, imaginaryPart_tmulConj, neg_eq_iff_add_eq_zero,
    ← two_smul ℝ, smul_eq_zero]
  simp

variable (W) in
/-- The vectors the conjugation of a complexification fixes are exactly the image of {lean}`W`, that
is, the elements $`1 \otimes w`. {tactic}`simp` rewrites {lean}`tmulConj W u = u` by the coordinate
test {name}`TauCeti.tmulConj_eq_self_iff_imaginaryPart_eq_zero` instead; rewrite by this lemma to
obtain the real vector. -/
theorem tmulConj_eq_self_iff (u : ℂ ⊗[ℝ] W) :
    tmulConj W u = u ↔ ∃ w : W, u = 1 ⊗ₜ[ℝ] w := by
  rw [tmulConj_eq_self_iff_imaginaryPart_eq_zero]
  refine ⟨fun hu ↦ ⟨realPart W u, complexification_ext (by simp) (by simp [hu])⟩, ?_⟩
  rintro ⟨w, rfl⟩
  simp

variable (W) in
/-- *A real vector space is the space of real points of its complexification*, through
$`w \mapsto 1 \otimes w`, with inverse the real part. -/
noncomputable def complexificationRealPointsEquiv : W ≃ₗ[ℝ] realPoints (tmulConj W) where
  toFun w := ⟨1 ⊗ₜ[ℝ] w, by simp⟩
  map_add' v w := Subtype.ext (TensorProduct.tmul_add _ v w)
  map_smul' r w := Subtype.ext (TensorProduct.tmul_smul r (1 : ℂ) w)
  invFun u := realPart W u
  left_inv := realPart_one_tmul W
  right_inv u := by
    obtain ⟨w, hw⟩ := (tmulConj_eq_self_iff W u).mp (mem_realPoints.mp u.property)
    exact Subtype.ext (by simp [hw])

/-- The identification of a real vector space with the real points of its complexification sends
{lean}`w` to $`1 \otimes w`. -/
@[simp]
theorem coe_complexificationRealPointsEquiv_apply (w : W) :
    (complexificationRealPointsEquiv W w : ℂ ⊗[ℝ] W) = 1 ⊗ₜ[ℝ] w :=
  (rfl)

/-- The inverse of the identification of a real vector space with the real points of its
complexification is the real part. -/
@[simp]
theorem complexificationRealPointsEquiv_symm_apply (u : realPoints (tmulConj W)) :
    (complexificationRealPointsEquiv W).symm u = realPart W u :=
  (rfl)

variable {W' : Type*} [AddCommGroup W'] [Module ℝ W']

/-- *The conjugation of a complexification commutes with every base-changed map*, because
{name}`LinearMap.baseChange` leaves the conjugated factor alone.  As a simp lemma it moves the
conjugation inward. -/
@[simp]
theorem tmulConj_baseChange (f : W →ₗ[ℝ] W') (u : ℂ ⊗[ℝ] W) :
    tmulConj W' (f.baseChange ℂ u) = f.baseChange ℂ (tmulConj W u) := by
  -- base change acts on the vector factor and `tmulConj` on the scalar factor, so they commute
  simpa only [coe_tmulConj, LinearMap.baseChange_eq_lTensor, LinearMap.comp_apply] using
    LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ Complex.conjAe.toLinearMap f).trans
      (LinearMap.lTensor_comp_rTensor _ Complex.conjAe.toLinearMap f).symm) u

/-- Base change commutes with {name}`realPart`. -/
@[simp] theorem realPart_baseChange (f : W →ₗ[ℝ] W') (u : ℂ ⊗[ℝ] W) :
    realPart W' (f.baseChange ℂ u) = f (realPart W u) := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u; simp

/-- Base change commutes with {name}`imaginaryPart`. -/
@[simp] theorem imaginaryPart_baseChange (f : W →ₗ[ℝ] W') (u : ℂ ⊗[ℝ] W) :
    imaginaryPart W' (f.baseChange ℂ u) = f (imaginaryPart W u) := by
  obtain ⟨v, w, rfl⟩ := exists_one_tmul_add_I_tmul u; simp

end Complexification

/-- Real descent intertwines tensor conjugation with the original conjugation: the canonical
real-descent equivalence identifies {name}`TauCeti.tmulConj` on {lean}`ℂ ⊗[ℝ] realPoints K` with
{lean}`K`. {tactic}`simp` uses it to turn tensor conjugation under {name}`TauCeti.realPointsEquiv`
into an application of {lean}`K`. It is a pre-simp lemma ({attr}`simp↓`), so it fires before
{tactic}`simp` rewrites the argument {lean}`x`; otherwise {name}`TauCeti.tmulConj_baseChange` would
first move the conjugation inside a base change {lean}`x`, and this lemma would no longer match. On
a double conjugation it leaves {lean}`K (K (realPointsEquiv hK x))`, which
{forward}`TauCeti.map_map_realPointsEquiv` cancels. -/
@[simp↓]
theorem realPointsEquiv_tmulConj (hK : Function.Involutive K)
    (x : ℂ ⊗[ℝ] realPoints K) :
    realPointsEquiv hK (tmulConj (realPoints K) x) = K (realPointsEquiv hK x) := by
  have h := ((tmulConj_involutive (realPoints K)).comp_eq_comp_iff_mapsTo_realPoints
    (realPointsEquiv hK).toLinearMap).mpr fun u hu ↦ by
      obtain ⟨w, rfl⟩ := (tmulConj_eq_self_iff (realPoints K) u).mp (mem_realPoints.mp hu)
      simpa only [LinearEquiv.coe_toLinearMap, realPointsEquiv_tmul, one_smul,
          SetLike.mem_coe] using
        w.property
  simpa only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using (LinearMap.congr_fun h x).symm

/-- {lean}`K` cancels against itself on the image of the real-descent equivalence. {tactic}`simp`
cannot use {lean}`hK` by itself, but here it reads {lean}`hK` off
{lean}`TauCeti.realPointsEquiv hK`, so it cancels the two applications of {lean}`K` that
{name}`TauCeti.realPointsEquiv_tmulConj` leaves on a double tensor conjugation. -/
@[simp]
theorem map_map_realPointsEquiv (hK : Function.Involutive K) (x : ℂ ⊗[ℝ] realPoints K) :
    K (K (realPointsEquiv hK x)) = realPointsEquiv hK x :=
  hK _

end TauCeti

namespace LinearEquiv

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℝ W]
  (e : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

open TauCeti

/-- The conjugation of {lean}`V` transported from the tensor conjugation {name}`TauCeti.tmulConj`
through a complexification equivalence {lean}`e : ℂ ⊗[ℝ] W ≃ₗ[ℂ] V`: it sends $`v` to
$`e(\operatorname{tmulConj}(W, e^{-1}(v)))`
({forward}`LinearEquiv.conjugationOfComplexification_apply`), so $`e(c \otimes w)` goes to
$`e(\operatorname{conj}(c) \otimes w)`. -/
noncomputable def conjugationOfComplexification : V →ₛₗ[starRingEnd ℂ] V :=
  e.arrowCongrAddEquiv e (tmulConj W)

/-- The defining transport formula for tensor conjugation. -/
theorem conjugationOfComplexification_apply (v : V) :
    conjugationOfComplexification e v = e (tmulConj W (e.symm v)) := by
  simp only [conjugationOfComplexification, arrowCongrAddEquiv_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The transport formula read through {lean}`e`: the transported conjugation of {lean}`e u` is
{lean}`e` of the tensor conjugation of {lean}`u`. As a simp lemma it moves the conjugation inside
{lean}`e`. -/
@[simp]
theorem conjugationOfComplexification_apply_apply (u : ℂ ⊗[ℝ] W) :
    conjugationOfComplexification e (e u) = e (tmulConj W u) := by
  rw [conjugationOfComplexification_apply, e.symm_apply_apply]

/-- Applying the transported tensor conjugation twice gives back the input. It is a pre-simp lemma
({attr}`simp↓`), so it cancels the two conjugations before {tactic}`simp` rewrites the inner one;
otherwise, at $`e` set to {name}`TauCeti.realPointsEquiv` applied to a proof hK that $`K` is
involutive, {forward}`TauCeti.conjugationOfComplexification_realPointsEquiv` would first turn both
into $`K`, and {tactic}`simp` cannot cancel $`K(K(v))` without the involutivity hypothesis hK on
$`K`. -/
@[simp↓]
theorem conjugationOfComplexification_conjugationOfComplexification (v : V) :
    conjugationOfComplexification e (conjugationOfComplexification e v) = v := by
  simp only [conjugationOfComplexification_apply, e.symm_apply_apply, tmulConj_tmulConj,
    e.apply_symm_apply]

/-- Transported tensor conjugation is involutive. -/
theorem conjugationOfComplexification_involutive :
    Function.Involutive (conjugationOfComplexification e) :=
  conjugationOfComplexification_conjugationOfComplexification e

/-- The exact fixed locus is the image of the real inclusion $`w \mapsto e (1 \otimes w)`. It is a
pre-simp lemma ({attr}`simp↓`), so it applies before {tactic}`simp` rewrites either side of the
equation; otherwise {name}`LinearEquiv.conjugationOfComplexification_apply_apply` would first
rewrite the left side at $`v = e(u)`, and
{forward}`TauCeti.conjugationOfComplexification_realPointsEquiv` would turn the transported
conjugation into $`K` at $`e` set to {name}`TauCeti.realPointsEquiv` applied to a proof hK that $`K`
is involutive, and this lemma would no longer match. -/
@[simp↓]
theorem conjugationOfComplexification_eq_self_iff (v : V) :
    conjugationOfComplexification e v = v ↔ ∃ w : W, e (1 ⊗ₜ[ℝ] w) = v := by
  rw [conjugationOfComplexification_apply, ← e.eq_symm_apply, tmulConj_eq_self_iff]
  exact exists_congr fun w ↦ by rw [e.symm_apply_eq, eq_comm]

/-- A conjugate-linear map fixing the image of the real inclusion pointwise is the transported
conjugation.  No involutivity assumption on the competing map is necessary. -/
theorem conjugationOfComplexification_unique (K : V →ₛₗ[starRingEnd ℂ] V)
    (hfix : ∀ w : W, K (e (1 ⊗ₜ[ℝ] w)) = e (1 ⊗ₜ[ℝ] w)) :
    K = conjugationOfComplexification e := by
  -- the identity carries the real points of the transported conjugation into those of `K`
  have h := ((conjugationOfComplexification_involutive e).comp_eq_comp_iff_mapsTo_realPoints
    LinearMap.id).mpr fun v hv ↦ by
      obtain ⟨w, rfl⟩ := (conjugationOfComplexification_eq_self_iff e v).mp (mem_realPoints.mp hv)
      simpa only [LinearMap.id_apply, SetLike.mem_coe, mem_realPoints] using hfix w
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using h

/-- Transported conjugation is natural under complex-linear maps carrying the image of one real
inclusion into the other.  No map between the real carriers is needed, and {lean}`A` need not be
invertible. -/
theorem conjugationOfComplexification_natural {W' V' : Type*} [AddCommGroup W'] [Module ℝ W']
    [AddCommGroup V'] [Module ℂ V'] (e' : (ℂ ⊗[ℝ] W') ≃ₗ[ℂ] V') (A : V →ₗ[ℂ] V')
    (hreal : ∀ w, ∃ w' : W', A (e (1 ⊗ₜ[ℝ] w)) = e' (1 ⊗ₜ[ℝ] w')) (v : V) :
    conjugationOfComplexification e' (A v) = A (conjugationOfComplexification e v) := by
  have h := ((conjugationOfComplexification_involutive e).comp_eq_comp_iff_mapsTo_realPoints
    A).mpr fun u hu ↦ by
      obtain ⟨w, rfl⟩ := (conjugationOfComplexification_eq_self_iff e u).mp (mem_realPoints.mp hu)
      obtain ⟨w', hw'⟩ := hreal w
      exact mem_realPoints.mpr
        ((conjugationOfComplexification_eq_self_iff e' _).mpr ⟨w', hw'.symm⟩)
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun h v

end LinearEquiv

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {K : V →ₛₗ[starRingEnd ℂ] V}

/-- Transporting the tensor conjugation through the canonical real-descent equivalence gives back
{lean}`K`.  As a simp lemma it turns the transported conjugation into {lean}`K`. -/
@[simp]
theorem conjugationOfComplexification_realPointsEquiv (hK : Function.Involutive K) :
    (realPointsEquiv hK).conjugationOfComplexification = K :=
  ((realPointsEquiv hK).conjugationOfComplexification_unique K fun w ↦ by simp).symm

end TauCeti
