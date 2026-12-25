/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.Algebra.Ring.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Data.Set.Image
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The completions of a CM field at finitely many conjugation-stable places

Let $`E` be a CM field with finite adeles $`\mathbb{A}_f`, and $`S` a finite set of finite places of
$`E`. Write $`T = S \cup \operatorname{conj}(S)` for the set of the places of $`S` and their
conjugates. This file defines the product $`E_T = \prod_{w \in T} E_w` of the completions of $`E` at
the places of $`T` ({forward_lean}`NumberField.IsCMField.CompletionsAt E S`), a topological ring,
and gives it the complex conjugation of $`E`: the component of $`\operatorname{conj}(y)` at $`w` is
the image of the component of $`y` at $`\operatorname{conj}(w)` under the isomorphism
$`E_{\operatorname{conj}(w)} \simeq E_w` extending the conjugation of $`E`. When the place of the
maximal totally real subfield below $`w` splits in $`E`, this exchanges the two different
completions $`E_w` and $`E_{\operatorname{conj}(w)}`; so the conjugation is not a product of
involutions of the factors, and this is why the product is its own type rather than a pi type,
which would carry the factorwise star structure.

The conjugation is the transport of the conjugation of $`\mathbb{A}_f` along the restriction
$`\mathbb{A}_f \to E_T` ({forward}`NumberField.IsCMField.CompletionsAt.restrict`), which therefore
commutes with conjugation ({forward}`NumberField.IsCMField.CompletionsAt.restrict_star`). The
restriction has the continuous section {forward}`NumberField.IsCMField.CompletionsAt.extendByZero`
that extends by zero outside $`T`, built from the decomposition
$`\mathbb{A}_f \simeq E_T \times \mathbb{A}_f^T` of the finite adeles along $`T`
({name}`IsDedekindDomain.FiniteAdeleRing.awayEquiv`).

On invertible matrices, extending by the identity matrix outside $`T` is a continuous homomorphism
$`\operatorname{GL}_n(E_T) \to \operatorname{GL}_n(\mathbb{A}_f)`
({forward}`NumberField.IsCMField.CompletionsAt.extendGL`), and restricting and then extending is
cutting along the idempotent $`e_T \in \mathbb{A}_f` with component $`1` on $`T` and $`0` elsewhere
({forward}`NumberField.IsCMField.CompletionsAt.extendGL_map_restrict`). This lets a statement about
$`\operatorname{GL}_n(E_T)`, such as approximation by matrices over $`E`, be carried back to the
components of an adelic matrix at the places of $`T`.

Through the diagonal embedding, $`E_T` is an $`E`-algebra on which conjugation is semilinear. The
diagonal image of $`E` is dense in $`E_{\infty} \times E_T`, where $`E_{\infty}` is the ring of
infinite adeles: this is strong approximation in the adeles of $`E` omitting the finite places
outside $`T` ({name}`NumberField.AdeleRing.dense_range_algebraMap_add_supported`). And
$`E_{\infty} \times E_T` is a finite product of fields. These are the hypotheses of the
approximation theorem for unitary groups by Cayley coordinates
({name (scope := "TauCeti.Topology.Algebra.Matrix.UnitaryGroup.WeakApproximation")}`Matrix.unitaryGroupOf.topologicalClosure_map_eq_of_exists_star_ne`),
which
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation")}`NumberField.IsCMField.CompletionsAt.topologicalClosure_map_unitaryGroupOf_eq`
applies to $`E_{\infty} \times E_T`.

## Main definitions

* {forward}`NumberField.IsCMField.conjClosure` of $`S`: the set $`S \cup \operatorname{conj}(S)`.
* {forward}`NumberField.IsCMField.CompletionsAt` of $`E` and $`S`: the ring
  $`\prod_{w \in S \cup \operatorname{conj}(S)} E_w`, with complex conjugation as star structure.
* {forward}`NumberField.IsCMField.CompletionsAt.restrict` of $`S`: the restriction
  $`\mathbb{A}_f \to E_T`.
* {forward}`NumberField.IsCMField.CompletionsAt.extendByZero` of $`S`: its section
  $`E_T \to \mathbb{A}_f`, extending by zero.
* {forward}`NumberField.IsCMField.CompletionsAt.extendGL` of $`S`: the extension
  $`\operatorname{GL}_n(E_T) \to \operatorname{GL}_n(\mathbb{A}_f)` by the identity matrix.

## Main results

* {forward}`NumberField.IsCMField.CompletionsAt.restrict_star`: restriction commutes with
  conjugation.
* {forward}`NumberField.IsCMField.CompletionsAt.star_apply`: the components of a conjugate.
* {forward}`NumberField.IsCMField.CompletionsAt.extendGL_map_restrict`: restricting to $`T` and
  extending by the identity matrix is cutting along $`e_T`.
* {forward}`NumberField.IsCMField.CompletionsAt.denseRange_algebraMap_prod`: $`E` is dense in
  $`E_{\infty} \times E_T`.
* {forward}`NumberField.IsCMField.CompletionsAt.exists_star_dotProduct_mulVec_mem`: for any matrix
  $`K` over $`E`, a value of $`z^{\mathsf{H}} K z` over $`E_{\infty} \times E_T` is approximated by
  a value at a vector over $`E`.
* {forward}`NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one`: if such a value
  is $`1`, some vector over $`E` gives a value of positive real part at every infinite place and of
  valuation $`1` at every place of $`T`.
* {forward}`NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele`: the
  same from a vector over $`E_{\infty} \times \mathbb{A}_f`.
* {forward}`NumberField.IsCMField.CompletionsAt.exists_ringEquiv_pi`: $`E_{\infty} \times E_T` is a
  finite product of fields.

## References

* V. Platonov and A. Rapinchuk, _Algebraic Groups and Number Theory_, Academic Press (1994),
  Chapter 7.
* {forward (full := NumberField.IsCMField.CompletionsAt.exists_star_dotProduct_mulVec_mem)}`exists_star_dotProduct_mulVec_mem`
  and
  {forward (full := NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one)}`exists_re_pos_and_valuation_eq_one`
  are adapted from the strong approximation step and the choice of open set in the source's
  auxiliary lemma in [src/Lib/Adelic/Landherr.lean][Landherr] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  ({url}`https://github.com/lsernau/grh-lean`, commit [72fead1][grhlean-72fead1]).

[Landherr]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

universe u

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The set $`S \cup \operatorname{conj}(S)` of the places of a finite set {lean}`S` of finite
places of a CM field and of their conjugates: the smallest set of finite places containing {lean}`S`
and stable under conjugation. -/
abbrev conjClosure (S : Finset (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E)) :=
  (S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S

/-- The set $`S \cup \operatorname{conj}(S)` is finite. -/
theorem finite_conjClosure (S : Finset (HeightOneSpectrum (𝓞 E))) : (conjClosure S).Finite :=
  S.finite_toSet.union_preimage_conjPlace

/-- The set $`S \cup \operatorname{conj}(S)` is stable under conjugation. -/
theorem preimage_conjPlace_conjClosure (S : Finset (HeightOneSpectrum (𝓞 E))) :
    conjPlace ⁻¹' conjClosure S = conjClosure S :=
  Function.Involutive.preimage_union_preimage conjPlace_conjPlace _

/-- The conjugate of a place of $`S \cup \operatorname{conj}(S)` is a place of
$`S \cup \operatorname{conj}(S)`. -/
theorem conjPlace_mem_conjClosure {S : Finset (HeightOneSpectrum (𝓞 E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ conjClosure S) : w.conjPlace ∈ conjClosure S := by
  rw [← Set.mem_preimage, preimage_conjPlace_conjClosure]
  exact hw

variable (E) in
/-- *The completions of {lean}`E` at $`S \cup \operatorname{conj}(S)`*: for a finite set {lean}`S`
of finite places of a CM field {lean}`E`, the product $`E_T = \prod_{w \in T} E_w` of the
completions at the places of $`T = S \cup \operatorname{conj}(S)`. It is a topological ring with the
product structure, and its star structure is complex conjugation, which carries the component at
$`\operatorname{conj}(w)` to the component at $`w` ({name}`star_apply`); see the module docstring
for why it is not a pi type. -/
def CompletionsAt (S : Finset (HeightOneSpectrum (𝓞 E))) : Type _ :=
  ∀ w : ↥(conjClosure S), w.val.adicCompletion E

namespace CompletionsAt

variable (S : Finset (HeightOneSpectrum (𝓞 E)))

instance instCommRing : CommRing (CompletionsAt E S) :=
  inferInstanceAs <| CommRing <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instTopologicalSpace : TopologicalSpace (CompletionsAt E S) :=
  inferInstanceAs <| TopologicalSpace <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instIsTopologicalRing : IsTopologicalRing (CompletionsAt E S) :=
  inferInstanceAs <| IsTopologicalRing <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instT2Space : T2Space (CompletionsAt E S) :=
  inferInstanceAs <| T2Space <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instIsOpenUnits : IsOpenUnits (CompletionsAt E S) :=
  have := (finite_conjClosure S).to_subtype
  inferInstanceAs <| IsOpenUnits <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

/-- The family of the components of an element of $`E_T` at the places of $`T`. -/
def toFun (y : CompletionsAt E S) : ∀ w : ↥(conjClosure S), w.val.adicCompletion E :=
  y

/-- An element of $`E_T` is the family of its components at the places of $`T`. -/
instance instCoeFun :
    CoeFun (CompletionsAt E S) fun _ ↦ ∀ w : ↥(conjClosure S), w.val.adicCompletion E :=
  ⟨toFun S⟩

variable {S}

/-- An element of $`E_T` is determined by its components. -/
@[ext]
theorem ext {y z : CompletionsAt E S} (h : ∀ w, y w = z w) : y = z :=
  funext h

@[simp]
theorem zero_apply (w : ↥(conjClosure S)) : (0 : CompletionsAt E S) w = 0 :=
  (rfl)

@[simp]
theorem one_apply (w : ↥(conjClosure S)) : (1 : CompletionsAt E S) w = 1 :=
  (rfl)

@[simp]
theorem add_apply (y z : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (y + z) w = y w + z w :=
  (rfl)

@[simp]
theorem neg_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (-y) w = -y w :=
  (rfl)

@[simp]
theorem sub_apply (y z : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (y - z) w = y w - z w :=
  (rfl)

@[simp]
theorem mul_apply (y z : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (y * z) w = y w * z w :=
  (rfl)

variable (S) in
/-- $`E_T` is the product $`\prod_{w \in T} E_w` of the completions at the places of $`T`, as a
ring. -/
def equivPi :
    CompletionsAt E S ≃+* ∀ w : ↥(conjClosure S), w.val.adicCompletion E :=
  RingEquiv.refl _

@[simp]
theorem equivPi_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    equivPi S y w = y w :=
  (rfl)

@[simp]
theorem equivPi_symm_apply (y : ∀ w : ↥(conjClosure S), w.val.adicCompletion E)
    (w : ↥(conjClosure S)) :
    (equivPi S).symm y w = y w :=
  (rfl)

variable (S) in
/-- The identification of $`E_T` with the product of the completions is continuous. -/
theorem continuous_equivPi : Continuous (equivPi (E := E) S) :=
  continuous_id

variable (S) in
/-- The inverse identification of the product of the completions with $`E_T` is continuous. -/
theorem continuous_equivPi_symm : Continuous (equivPi (E := E) S).symm :=
  continuous_id

/-! ### Restriction and extension by zero -/

variable (S) in
/-- The *restriction* $`\mathbb{A}_f \to E_T` of a finite adele to its components at the places of
$`T = S \cup \operatorname{conj}(S)`. -/
def restrict : 𝔸ᶠ[E] →+* CompletionsAt E S :=
  (equivPi S).symm.toRingHom.comp (FiniteAdeleRing.restrictAt E (conjClosure S))

@[simp]
theorem restrict_apply (a : 𝔸ᶠ[E]) (w : ↥(conjClosure S)) :
    restrict S a w = a w.val := by
  simp [restrict]

variable (S) in
/-- The restriction $`\mathbb{A}_f \to E_T` is continuous. -/
@[fun_prop]
theorem continuous_restrict : Continuous (restrict (E := E) S) :=
  (continuous_equivPi_symm S).comp (FiniteAdeleRing.continuous_restrictAt E (conjClosure S))

/-- $`E_T` is an algebra over {lean}`E` through the diagonal embedding
$`E \to \mathbb{A}_f \to E_T`. -/
instance instAlgebra : Algebra E (CompletionsAt E S) :=
  ((restrict S).comp (algebraMap E 𝔸ᶠ[E])).toAlgebra

/-- The diagonal image of $`x \in E` in $`E_T` is the restriction of its image in $`\mathbb{A}_f`.
-/
theorem algebraMap_def (x : E) :
    algebraMap E (CompletionsAt E S) x = restrict S (algebraMap E 𝔸ᶠ[E] x) :=
  (rfl)

@[simp]
theorem algebraMap_apply (x : E) (w : ↥(conjClosure S)) :
    algebraMap E (CompletionsAt E S) x w = algebraMap E (w.val.adicCompletion E) x := by
  simp [algebraMap_def, HeightOneSpectrum.algebraMap_adicCompletion]

@[simp]
theorem smul_apply (x : E) (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (x • y) w = x • y w := by
  simp [Algebra.smul_def]

variable (S) in
/-- The *extension by zero* $`E_T \to \mathbb{A}_f`: the finite adele with the components of $`y` at
the places of $`T = S \cup \operatorname{conj}(S)` and $`0` elsewhere. It is a section of the
restriction ({forward}`restrict_extendByZero`), and a non-unital ring homomorphism. -/
def extendByZero : CompletionsAt E S →ₙ+* 𝔸ᶠ[E] :=
  (FiniteAdeleRing.extendByZeroAt (finite_conjClosure S)).comp
    (equivPi S).toRingHom.toNonUnitalRingHom

/-- At a place of $`T`, the extension by zero of {lean}`y` has the component of {lean}`y`. -/
@[simp]
theorem extendByZero_apply_of_mem (y : CompletionsAt E S) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ conjClosure S) :
    extendByZero S y w = y ⟨w, hw⟩ :=
  FiniteAdeleRing.extendByZeroAt_apply_of_mem _ _ hw

/-- Outside $`T`, the extension by zero of {lean}`y` has component $`0`. -/
@[simp]
theorem extendByZero_apply_of_notMem (y : CompletionsAt E S) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ conjClosure S) :
    extendByZero S y w = 0 :=
  FiniteAdeleRing.extendByZeroAt_apply_of_notMem _ _ hw

/-- Extending by zero and restricting gives back {lean}`y`. -/
@[simp]
theorem restrict_extendByZero (y : CompletionsAt E S) : restrict S (extendByZero S y) = y :=
  (equivPi S).symm_apply_eq.mpr (FiniteAdeleRing.restrictAt_extendByZeroAt _ _)

variable (S) in
/-- The extension by zero $`E_T \to \mathbb{A}_f` is continuous. -/
@[fun_prop]
theorem continuous_extendByZero : Continuous (extendByZero (E := E) S) :=
  (FiniteAdeleRing.continuous_extendByZeroAt (finite_conjClosure S)).comp
    (continuous_equivPi S)

/-! ### Complex conjugation -/

/-- Complex conjugation on $`E_T`: the restriction of the conjugate of any finite adele extending
$`y`, here its extension by zero. -/
instance instStar : Star (CompletionsAt E S) where
  star y := restrict S (star (extendByZero S y))

theorem star_def (y : CompletionsAt E S) : star y = restrict S (star (extendByZero S y)) :=
  (rfl)

/-- *Restriction commutes with conjugation*: the components of $`\operatorname{conj}(a)` at the
places of $`T` only involve the components of {lean}`a` there, $`T` being stable under conjugation.
-/
theorem restrict_star (a : 𝔸ᶠ[E]) : restrict S (star a) = star (restrict S a) := by
  refine ext fun w ↦ ?_
  rw [star_def, restrict_apply, restrict_apply,
    FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w.val),
    FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w.val),
    extendByZero_apply_of_mem _ (conjPlace_mem_conjClosure w.property), restrict_apply]

/-- Complex conjugation is a star structure on $`E_T`. -/
instance instStarRing : StarRing (CompletionsAt E S) where
  star := star
  star_involutive y := by
    rw [star_def y, ← restrict_star, star_star, restrict_extendByZero]
  star_mul y z := by
    rw [← restrict_extendByZero y, ← restrict_extendByZero z, ← map_mul, ← restrict_star,
      star_mul, map_mul, restrict_star, restrict_star]
  star_add y z := by
    rw [← restrict_extendByZero y, ← restrict_extendByZero z, ← map_add, ← restrict_star,
      star_add, map_add, restrict_star, restrict_star]

instance instContinuousStar : ContinuousStar (CompletionsAt E S) where
  continuous_star :=
    (continuous_restrict S).comp (continuous_star.comp (continuous_extendByZero S))

/-- Conjugation on $`E_T` is semilinear over {lean}`E`:
$`\operatorname{conj}(x \cdot y) = \operatorname{conj}(x) \cdot \operatorname{conj}(y)`. -/
instance instStarModule : StarModule E (CompletionsAt E S) where
  star_smul x y := by
    rw [Algebra.smul_def, Algebra.smul_def, star_mul, mul_comm, algebraMap_def, algebraMap_def,
      ← restrict_star, ← algebraMap_star_comm]

/-- *Components of a conjugate*: the component of $`\operatorname{conj}(y)` at a place {lean}`w` of
$`T` is the image of the component of {lean}`y` at $`\operatorname{conj}(w)` under the isomorphism
$`E_{\operatorname{conj}(w)} \simeq E_w` extending the conjugation of {lean}`E`. -/
theorem star_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (star y) w = adicCompletionCongr w.val.conjPlace w.val (complexConj E).toRingEquiv
      (valuation_complexConj w.val)
      (y ⟨w.val.conjPlace, conjPlace_mem_conjClosure w.property⟩) := by
  rw [star_def, restrict_apply,
    FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w.val),
    extendByZero_apply_of_mem]

/-! ### Extension of invertible matrices by the identity -/

variable (S) in
/-- The *extension by the identity*
$`\operatorname{GL}_n(E_T) \to \operatorname{GL}_n(\mathbb{A}_f)`: the invertible matrix with the
components of $`g` at the places of $`T = S \cup \operatorname{conj}(S)` and the identity matrix
elsewhere ({forward}`extendGL_apply_of_mem`, {forward}`extendGL_apply_of_notMem`). Through the
decomposition $`\mathbb{A}_f \simeq E_T \times \mathbb{A}_f^T`, it is $`g \mapsto (g, 1)`. -/
def extendGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι (CompletionsAt E S) →* GL ι 𝔸ᶠ[E] :=
  Units.map <| ((((FiniteAdeleRing.awayEquiv (𝓞 E) E
      (finite_conjClosure S)).symm.toAlgEquiv.toRingEquiv : _ →+* 𝔸ᶠ[E]).comp
      ((equivPi S).toRingHom.prodMap (RingHom.id _))).mapMatrix.toMonoidHom).comp
    ((Matrix.prodRingEquiv ι (CompletionsAt E S)
      (FiniteAdeleRing.Away (𝓞 E) E (conjClosure S))).symm.toMonoidHom.comp
      (MonoidHom.inl (Matrix ι ι (CompletionsAt E S))
        (Matrix ι ι (FiniteAdeleRing.Away (𝓞 E) E (conjClosure S)))))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of the extension of {lean}`g` are the finite adeles with the entries of {lean}`g` at
the places of $`T` and the entries of the identity matrix elsewhere. -/
theorem val_extendGL (g : GL ι (CompletionsAt E S)) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) = Matrix.of fun i j ↦
      (FiniteAdeleRing.awayEquiv (𝓞 E) E (finite_conjClosure S)).symm
        (equivPi S ((g : Matrix ι ι (CompletionsAt E S)) i j), (1 : Matrix ι ι _) i j) :=
  (rfl)

/-- At a place of $`T`, the entries of the extension of {lean}`g` are those of {lean}`g`. -/
@[simp]
theorem extendGL_apply_of_mem (g : GL ι (CompletionsAt E S)) (i j : ι)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ conjClosure S) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) i j w =
      (g : Matrix ι ι (CompletionsAt E S)) i j ⟨w, hw⟩ := by
  rw [val_extendGL, Matrix.of_apply, FiniteAdeleRing.awayEquiv_symm_apply_of_mem _ _ _ _ w hw]
  -- `equivPi S` is the identity of the underlying product
  rfl

/-- Outside $`T`, the entries of the extension of {lean}`g` are those of the identity matrix. -/
@[simp]
theorem extendGL_apply_of_notMem (g : GL ι (CompletionsAt E S)) (i j : ι)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ conjClosure S) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) i j w = (1 : Matrix ι ι 𝔸ᶠ[E]) i j w := by
  rw [val_extendGL, Matrix.of_apply, FiniteAdeleRing.awayEquiv_symm_apply_of_notMem _ _ _ _ w hw]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq, FiniteAdeleRing.Away.one_apply, FiniteAdeleRing.one_apply]
  · simp only [Matrix.one_apply_ne h, FiniteAdeleRing.Away.zero_apply,
      FiniteAdeleRing.zero_apply]

/-- An entry of {lean}`g` agrees with the identity entry exactly when its extension does. -/
@[simp]
theorem extendGL_apply_eq_one_apply_iff (g : GL ι (CompletionsAt E S)) (i j : ι) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) i j = (1 : Matrix ι ι 𝔸ᶠ[E]) i j ↔
      (g : Matrix ι ι (CompletionsAt E S)) i j = (1 : Matrix ι ι (CompletionsAt E S)) i j := by
  have hone : (extendGL S ι (1 : GL ι (CompletionsAt E S)) : Matrix ι ι 𝔸ᶠ[E]) = 1 := by
    rw [map_one, Units.val_one]
  -- The second coordinate of each extended entry is the same identity entry.
  simp only [← hone, val_extendGL, Matrix.of_apply, EquivLike.apply_eq_iff_eq,
    Prod.mk.injEq, eq_self, and_true, Units.val_one]

/-- Restricting an invertible matrix extended by the identity recovers the original matrix. -/
@[simp]
theorem map_restrict_extendGL (g : GL ι (CompletionsAt E S)) :
    GeneralLinearGroup.map (restrict S) (extendGL S ι g) = g := by
  refine Units.ext <| Matrix.ext fun i j ↦ ext fun w ↦ ?_
  rw [GeneralLinearGroup.map_apply, restrict_apply, extendGL_apply_of_mem g i j w.property]

/-- The extension of an invertible matrix projects to the identity outside $`T`. -/
@[simp]
theorem map_proj_extendGL_eq_one_of_notMem (g : GL ι (CompletionsAt E S))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ conjClosure S) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E)
      (extendGL S ι g) = 1 := by
  rw [← GeneralLinearGroup.map_one (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)]
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  simpa only [GeneralLinearGroup.map_apply, Units.val_one,
    RingHom.coe_coe, FiniteAdeleRing.proj_apply] using
    extendGL_apply_of_notMem g i j hw

variable (S ι) in
/-- The extension by the identity $`\operatorname{GL}_n(E_T) \to \operatorname{GL}_n(\mathbb{A}_f)`
is continuous. -/
@[fun_prop]
theorem continuous_extendGL : Continuous (extendGL (E := E) S ι) := by
  refine Units.continuous_map (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  exact (FiniteAdeleRing.awayEquiv (𝓞 E) E (finite_conjClosure S)).symm.continuous.comp
    (((continuous_equivPi S).comp ((continuous_apply j).comp (continuous_apply i))).prodMk
      continuous_const)

/-- *Restricting and extending is cutting*: restricting $`g \in \operatorname{GL}_n(\mathbb{A}_f)`
to the places of $`T` and extending by the identity matrix is cutting {lean}`g` along the idempotent
$`e_T` with component $`1` on $`T` and $`0` elsewhere, $`e_T \cdot g + (1 - e_T) \cdot 1`. -/
theorem extendGL_map_restrict (g : GL ι 𝔸ᶠ[E]) :
    extendGL S ι (GeneralLinearGroup.map (restrict S) g) =
      (FiniteAdeleRing.isIdempotentElem_indicatorOne (conjClosure S)).cutGL g := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun w ↦ ?_
  rw [IsIdempotentElem.val_cutGL, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    FiniteAdeleRing.add_apply, smul_eq_mul, smul_eq_mul, FiniteAdeleRing.mul_apply,
    FiniteAdeleRing.mul_apply]
  by_cases hw : w ∈ conjClosure S
  · rw [extendGL_apply_of_mem _ _ _ hw, FiniteAdeleRing.sub_apply,
      FiniteAdeleRing.indicatorOne_apply_of_mem hw]
    simp only [GeneralLinearGroup.map_apply, restrict_apply, one_mul, FiniteAdeleRing.one_apply,
      sub_self, zero_mul, add_zero]
  · rw [extendGL_apply_of_notMem _ _ _ hw, FiniteAdeleRing.sub_apply,
      FiniteAdeleRing.indicatorOne_apply_of_notMem hw]
    simp only [zero_mul, FiniteAdeleRing.one_apply, sub_zero, one_mul, zero_add]

/-! ### Approximation by the field, and the product of the fields -/

variable (S) in
/-- *{lean}`E` is dense in $`E_{\infty} \times E_T`*: the diagonal image of {lean}`E` in the product
of the infinite adeles and the completions at the places of $`T = S \cup \operatorname{conj}(S)` is
dense. This is strong approximation in the adeles omitting the finite places outside $`T`
({name}`NumberField.AdeleRing.dense_range_algebraMap_add_supported`), read through the continuous
surjection $`\mathbb{A} \to E_{\infty} \times E_T` that kills the adeles supported outside $`T`. -/
theorem denseRange_algebraMap_prod :
    DenseRange (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S)) := by
  let P : AdeleRing (𝓞 E) E → InfiniteAdeleRing E × CompletionsAt E S :=
    fun a ↦ (a.1, restrict S a.2)
  have hP : Continuous P := continuous_fst.prodMk ((continuous_restrict S).comp continuous_snd)
  have hsurj : Function.Surjective P := fun y ↦ ⟨(y.1, extendByZero S y.2), by
    simp only [P, restrict_extendByZero]⟩
  have hT : (conjClosure S)ᶜ.Nonempty :=
    (finite_conjClosure S).infinite_compl.nonempty
  refine (hsurj.denseRange.dense_image hP
    (AdeleRing.dense_range_algebraMap_add_supported hT)).mono ?_
  rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩, rfl⟩
  obtain ⟨hu₁, hu₂⟩ := AdeleRing.mem_supported.1 hu
  refine ⟨x, Prod.ext ?_ (ext fun w ↦ ?_)⟩
  · simp only [P, AdeleRing.fst_add, hu₁, add_zero, AdeleRing.algebraMap_fst_def,
      Prod.algebraMap_apply]
  · simp only [P, AdeleRing.snd_add, restrict_apply, AdeleRing.algebraMap_snd_def,
      Prod.algebraMap_apply, algebraMap_def]
    rw [FiniteAdeleRing.add_apply, hu₂ w.val (not_not_intro w.property), add_zero]

variable (S) in
/-- *Approximating a value of $`z^{\mathsf{H}} K z` over $`E_{\infty} \times E_T`.* Let {lean}`K` be
an arbitrary matrix over {lean}`E` (not necessarily hermitian) and {lean}`z` a vector over
$`E_{\infty} \times E_T` such that $`z^{\mathsf{H}} K z` lies in an open set {lean}`U`. Then some
vector $`u` over {lean}`E` has $`u^{\mathsf{H}} K u \in U` as well. -/
theorem exists_star_dotProduct_mulVec_mem {n : Type*} [Fintype n] (K : Matrix n n E)
    {U : Set (InfiniteAdeleRing E × CompletionsAt E S)} (hU : IsOpen U)
    {z : n → InfiniteAdeleRing E × CompletionsAt E S}
    (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z ∈ U) :
    ∃ u : n → E, algebraMap E _ (star u ⬝ᵥ K *ᵥ u) ∈ U := by
  -- The form is continuous on vectors over `E_∞ × E_T`, and vectors over `E` are dense there.
  let f (y : n → InfiniteAdeleRing E × CompletionsAt E S) :
      InfiniteAdeleRing E × CompletionsAt E S :=
    star y ⬝ᵥ K.map (algebraMap E _) *ᵥ y
  have hf : Continuous f :=
    continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hd : DenseRange fun (u : n → E) i ↦
      algebraMap E (InfiniteAdeleRing E × CompletionsAt E S) (u i) :=
    DenseRange.piMap fun _ ↦ denseRange_algebraMap_prod S
  obtain ⟨u, hu⟩ := hd.exists_mem_open (hU.preimage hf) ⟨z, hz⟩
  refine ⟨u, ?_⟩
  simpa only [f, Set.mem_preimage, dotProduct, mulVec, map_sum, map_mul, Pi.star_apply,
    Matrix.map_apply, algebraMap_star_comm] using hu

variable (S) in
/-- *A value positive at infinity and a unit at $`T`.* Let {lean}`K` be a matrix over {lean}`E` and
{lean}`z` a vector over $`E_{\infty} \times E_T` with $`z^{\mathsf{H}} K z = 1`. Then some vector
$`u` over {lean}`E` has $`u^{\mathsf{H}} K u` of positive real part under every infinite place and
of valuation $`1` at every place of $`T`. -/
theorem exists_re_pos_and_valuation_eq_one {n : Type*} [Fintype n] (K : Matrix n n E)
    {z : n → InfiniteAdeleRing E × CompletionsAt E S}
    (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, (∀ v : InfinitePlace E, 0 < (v.embedding (star u ⬝ᵥ K *ᵥ u)).re) ∧
      ∀ w ∈ conjClosure S, w.valuation E (star u ⬝ᵥ K *ᵥ u) = 1 := by
  -- Both conditions define an open set `U` of `E_∞ × E_T` containing `1`.
  let U : Set (InfiniteAdeleRing E × CompletionsAt E S) :=
    Set.univ.pi (fun v ↦ {x | 0 < (InfinitePlace.Completion.extensionEmbedding v x).re}) ×ˢ
      Set.univ.pi fun w ↦ {x | Valued.v x = 1}
  have hU : IsOpen U := by
    refine (isOpen_set_pi Set.finite_univ fun v _ ↦ isOpen_lt continuous_const
      (Complex.continuous_re.comp
        (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)).prod
      (isOpen_set_pi (@Set.finite_univ _ (finite_conjClosure S).to_subtype) fun w _ ↦ ?_)
    -- The unit sphere of a valued field is open.
    have hset : {x : w.val.adicCompletion E | Valued.v x = 1} =
        {x | Valued.v.restrict x = Valued.v.restrict (1 : w.val.adicCompletion E)} := by
      ext x
      simp
    rw [hset]
    exact Valued.isOpen_sphere _ (by simp)
  obtain ⟨u, hu⟩ := exists_star_dotProduct_mulVec_mem S K hU (z := z) (by
    rw [hz]
    -- The components of `1` are `1`: `E_∞` is a product, and `CompletionsAt.one_apply`.
    exact ⟨fun v _ ↦ (by simp : 0 < (InfinitePlace.Completion.extensionEmbedding v 1).re),
      fun w _ ↦ (congrArg Valued.v (CompletionsAt.one_apply w)).trans (map_one _)⟩)
  refine ⟨u, fun v ↦ by simpa using hu.1 v (Set.mem_univ v), fun w hw ↦ ?_⟩
  -- The component at `w` of the image of `x ∈ E` is its image in the completion at `w`.
  have h := (congrArg Valued.v (CompletionsAt.algebraMap_apply _ ⟨w, hw⟩)).symm.trans
    (hu.2 ⟨w, hw⟩ (Set.mem_univ _))
  rwa [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply] at h

variable (S) in
/-- *A value positive at infinity and a unit at $`T`, from an adelic vector.* Let {lean}`K` be a
matrix over {lean}`E` and {lean}`z` a vector over $`E_{\infty} \times \mathbb{A}_f` with
$`z^{\mathsf{H}} K z = 1`. Then some vector $`u` over {lean}`E` has $`u^{\mathsf{H}} K u` of
positive real part under every infinite place and of valuation $`1` at every place of $`T`. -/
theorem exists_re_pos_and_valuation_eq_one_of_adele {n : Type*} [Fintype n] (K : Matrix n n E)
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, (∀ v : InfinitePlace E, 0 < (v.embedding (star u ⬝ᵥ K *ᵥ u)).re) ∧
      ∀ w ∈ conjClosure S, w.valuation E (star u ⬝ᵥ K *ᵥ u) = 1 := by
  -- Restricting `z` to `E_∞ × E_T` keeps the value `1`.
  let r : InfiniteAdeleRing E × 𝔸ᶠ[E] →+* InfiniteAdeleRing E × CompletionsAt E S :=
    (RingHom.id _).prodMap (restrict S)
  have hr_star (a : InfiniteAdeleRing E × 𝔸ᶠ[E]) : r (star a) = star (r a) :=
    Prod.ext rfl (restrict_star a.2)
  have hr_alg (x : E) : r (algebraMap E _ x) = algebraMap E _ x :=
    Prod.ext rfl (algebraMap_def x).symm
  refine exists_re_pos_and_valuation_eq_one S K (z := fun i ↦ r (z i)) ?_
  simpa only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, Pi.star_apply, hr_star,
    hr_alg, map_one] using congrArg r hz

end CompletionsAt

/-- *$`E_{\infty} \times E_T` is a finite product of fields*: the product of the infinite
completions and of the completions at the places of $`T = S \cup \operatorname{conj}(S)`. -/
theorem CompletionsAt.exists_ringEquiv_pi {E : Type u} [Field E] [NumberField E] [IsCMField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ (I : Type u) (_ : Finite I) (L : I → Type u) (_ : ∀ i, Field (L i)),
      Nonempty (InfiniteAdeleRing E × CompletionsAt E S ≃+* ∀ i, L i) := by
  have := (finite_conjClosure S).to_subtype
  let L : InfinitePlace E ⊕ ↥(conjClosure S) → Type u :=
    Sum.elim (fun w ↦ w.Completion) (fun w ↦ w.val.adicCompletion E)
  let hL (i) : Field (L i) := Sum.rec (motive := fun i ↦ Field (L i))
    (fun w ↦ (inferInstance : Field w.Completion))
    (fun w ↦ (inferInstance : Field (w.val.adicCompletion E))) i
  exact ⟨_, inferInstance, L, hL,
    ⟨((RingEquiv.refl _).prodCongr (equivPi S)).trans (RingEquiv.sumPiEquivProdPi L).symm⟩⟩

end NumberField.IsCMField
