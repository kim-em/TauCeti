/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Matrix.GeneralLinearGroup.upperRightHom` occurs in the statement of `map_upperRightHom`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.RingTheory.Ideal.Quotient.Defs
-- Non-public: diagonal matrices give the reverse inclusion in `map_det_ker_map_quotientMk`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of scalars on general linear groups

{name}`Matrix.GeneralLinearGroup.map` $`f`, a monoid hom from $`\operatorname{GL}(n, R)` to
$`\operatorname{GL}(n, S)`, applies a ring hom $`f` from $`R` to $`S` entrywise. Mathlib gives its
functoriality ({forward_lean (ns := Matrix)}`map_id`,
{name (full := Matrix.GeneralLinearGroup.map_comp)}`map_comp`,
{name (full := Matrix.GeneralLinearGroup.map_comp_apply)}`map_comp_apply`) but says nothing about
injectivity or negation, nor about how the map interacts with the positive-determinant subgroup, all
of which a construction transporting a group of matrices along a change of scalars needs.

## Main results

* {forward}`Matrix.GeneralLinearGroup.map_eq_unitsMap`: {forward_lean (ns := Matrix)}`map f` is
  {name}`Units.map` of {name}`RingHom.mapMatrix` applied to $`f`, the form of lemmas stated for
  semiring homomorphisms.
* {forward}`Matrix.GeneralLinearGroup.piEquiv_apply_eq_map_eval`: a component of a matrix over a
  product is its image under evaluation.
* {forward}`Matrix.GeneralLinearGroup.piEquiv_mapEquiv_apply_eq_map` and
  {forward}`Matrix.GeneralLinearGroup.det_piEquiv_mapEquiv`: after a coefficient ring isomorphism to
  a product, the component and its determinant are obtained by the composite evaluation map.
* {forward}`Matrix.GeneralLinearGroup.map_injective`: entrywise application of an injective ring hom
  is injective on general linear groups.
* {forward}`Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective`: along an injective ring hom
  $`f`, an invertible matrix comes from the source exactly when its entries and those of its inverse
  lie in the range of $`f`; {forward}`Matrix.GeneralLinearGroup.mem_range_map_iff` drops the inverse
  and injectivity hypotheses when the source is a field,
  {forward}`Matrix.GeneralLinearGroup.mem_range_map_subtype_iff` is the case of the inclusion of a
  subring, and {forward}`Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff` compares the
  subrings on the two sides of a ring hom.
* {forward}`Matrix.GeneralLinearGroup.mul_inv_entry_mem`: an entry of $`(x \cdot y)^{-1}` lies in an
  additive submonoid whenever every summand of $`y^{-1} \cdot x^{-1}` at that entry does.
* {forward}`Matrix.GeneralLinearGroup.map_neg`: change of scalars commutes with negation.
* {forward}`Matrix.GeneralLinearGroup.map_iterate`: iterating {forward_lean (ns := Matrix)}`map σ`
  equals $`\operatorname{map}(\sigma^l)`.
* {forward}`Matrix.GeneralLinearGroup.map_mul_mul_eq_mul_mul` and
  {forward}`Matrix.GeneralLinearGroup.map_inv_mul_eq_mul_inv`:
  invertible horizontal matrices satisfying $`\sigma(G) A = B G` compose and invert.
* {forward}`Matrix.GeneralLinearGroup.coe_map_inv_mulVec_map_mulVec`: after change of scalars,
  $`g^{-1}` undoes $`g` on vectors.
* {forward}`Matrix.inv_mulVec_mulVec_comp`: for any invertible matrix
  $`U \in \operatorname{Matrix}(\iota, \iota, K)^\times` satisfying $`M \cdot \varphi(U) = U` (with
  $`\varphi` applied entrywise to $`U`), left multiplication by $`U^{-1}` intertwines
  $`y \mapsto M (\varphi \circ y)` with $`y \mapsto \varphi \circ y`.
* {forward}`Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff`: the kernel of reduction modulo an
  ideal $`I` consists of the matrices congruent to the identity matrix entrywise modulo $`I`.
* {forward}`Matrix.GeneralLinearGroup.scalar_mem_ker_map_quotientMk_iff`: a scalar matrix lies in
  this kernel exactly when its scalar is congruent to $`1`, for nonempty $`n`.
* {forward}`Matrix.GeneralLinearGroup.ker_map_quotientMk_mono`: that kernel decreases with the
  ideal.
* {forward}`Matrix.GeneralLinearGroup.map_det_ker_map_quotientMk`: the determinants of that kernel
  are the units congruent to $`1` modulo $`I`.
* {forward}`Matrix.GeneralLinearGroup.map_upperRightHom`: change of scalars sends the unipotent
  matrix $`[[1, b], [0, 1]]` to the unipotent matrix with entry $`f(b)`.
* {forward}`Matrix.GeneralLinearGroup.map_mem_glpos_iff`: a monotone ring hom preserves and reflects
  membership in the positive-determinant subgroups.
* {forward}`TauCeti.glMapMulAut`: a group acting on a semiring $`R` by ring automorphisms acts on
  $`\operatorname{GL}(n, R)` entrywise, by group automorphisms.
* {forward}`Matrix.SpecialLinearGroup.map_mapGL_int`: over $`\mathbb{Z}`, applying any ring hom from
  $`S` to $`T` after $`\operatorname{mapGL}(S)` is $`\operatorname{mapGL}(T)`; for instance reducing
  $`\operatorname{SL}(n, \mathbb{Z})` modulo $`m` and then modulo $`n \mid m` is reducing modulo
  $`n`.
* {forward}`Subgroup.map_mapGL`: extending a subgroup of $`\operatorname{SL}(n, R)` to
  $`\operatorname{GL}(n, S)` and then to $`\operatorname{GL}(n, T)` agrees with extending it
  directly to $`\operatorname{GL}(n, T)`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [CommRing S]

/-- Change of scalars {forward_lean (ns := Matrix)}`map f` is {name}`Units.map` of the entrywise
ring hom {name}`RingHom.mapMatrix` of $`f`; this lets a lemma stated with {name}`Units.map`, such as
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose")}`Matrix.GeneralLinearGroup.map_inverseTranspose`,
be applied to {forward_lean (ns := Matrix)}`map f`. -/
theorem map_eq_unitsMap (f : R →+* S) :
    map (n := n) f = Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) := rfl

/-- Entrywise transport of an invertible matrix cancels with the inverse transport. -/
@[simp]
theorem unitsMap_mapMatrix_symm_apply_apply {A B : Type*} [Semiring A] [Semiring B]
    (σ : A ≃+* B) (G : GL n A) :
    Units.map (RingHom.mapMatrix (m := n) (σ.symm : B →+* A) : Matrix n n B →* Matrix n n A)
      (Units.map (RingHom.mapMatrix (m := n) (σ : A →+* B) : Matrix n n A →* Matrix n n B) G) =
        G :=
  (Units.mapEquiv (σ.mapMatrix (m := n)).toMulEquiv).symm_apply_apply G

/-- Forward transport cancels inverse transport on invertible matrices. -/
@[simp]
theorem unitsMap_mapMatrix_apply_symm_apply {A B : Type*} [Semiring A] [Semiring B]
    (σ : A ≃+* B) (G : GL n B) :
    Units.map (RingHom.mapMatrix (m := n) (σ : A →+* B) : Matrix n n A →* Matrix n n B)
      (Units.map (RingHom.mapMatrix (m := n) (σ.symm : B →+* A) : Matrix n n B →* Matrix n n A) G) =
        G :=
  unitsMap_mapMatrix_symm_apply_apply σ.symm G


/-- After change of scalars along {lean}`f`, the matrix of {lean}`g` factors as $`F (F^{-1} g)` for
any {lean}`F`. -/
theorem map_val_eq_mul_inv_mul (F : GL n S) (f : R →+* S) (g : GL n R) :
    (g : Matrix n n R).map f = (F : Matrix n n S) * ((F⁻¹ * map f g : GL n S) : Matrix n n S) := by
  rw [← Units.val_mul, mul_inv_cancel_left, val_map_apply]

/-- The entry $`(i, j)` of $`F g`, {lean}`g` read along {lean}`f`, is the coordinate {lean}`i` of
{lean}`F` applied to the column {lean}`j` of {lean}`g` read along {lean}`f`. -/
theorem mul_map_apply (F : GL n S) (f : R →+* S) (g : GL n R) (i j : n) :
    ((F * map f g : GL n S) : Matrix n n S) i j =
      ((F : Matrix n n S) *ᵥ (f ∘ (g : Matrix n n R).col j)) i := by
  rw [← col_map, ← val_map_apply, ← col_mul_eq_mulVec_col, col_apply, Units.val_mul]

/-- The component of an invertible matrix over a product of rings is its image under the
corresponding evaluation homomorphism. -/
theorem piEquiv_apply_eq_map_eval {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (g : GL n (∀ i, A i)) (i : ι) : piEquiv A g i = map (Pi.evalRingHom A i) g := by
  ext j k
  simp

/-- Evaluation after transporting along a ring isomorphism to a product is the matrix
map for the composite coefficient homomorphism. -/
theorem piEquiv_mapEquiv_apply_eq_map {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (e : R ≃+* (∀ i, A i)) (g : GL n R) (i : ι) :
    piEquiv A (mapEquiv n e g) i = map ((Pi.evalRingHom A i).comp e.toRingHom) g := by
  rw [piEquiv_apply_eq_map_eval]
  ext j k
  simp

/-- The determinant in a product factor is the image of the determinant under the corresponding
coefficient homomorphism. -/
theorem det_piEquiv_mapEquiv {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (e : R ≃+* (∀ i, A i)) (g : GL n R) (i : ι) :
    det (piEquiv A (mapEquiv n e g) i) =
      Units.map ((Pi.evalRingHom A i).comp e.toRingHom).toMonoidHom (det g) := by
  rw [piEquiv_mapEquiv_apply_eq_map]
  exact Matrix.GeneralLinearGroup.map_det _ _

/-- *Entrywise application of an injective ring hom is injective on {lean}`GL n`.* A matrix over
{lean}`R` is determined by its image over {lean}`S`, and a unit by its underlying matrix. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := n) f) :=
  Units.map_injective (Matrix.map_injective hf)

/-- *Which invertible matrices come from {lean}`R`* along an injective ring hom {lean}`f : R →+* S`:
those whose entries, and whose inverse's entries, all lie in the range of {lean}`f`. Invertibility
over {lean}`R` is a condition on the inverse rather than a consequence of the determinant being a
unit of {lean}`S`, so the second clause cannot be dropped. -/
theorem mem_range_map_iff_of_injective {f : R →+* S} (hf : Function.Injective f) {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) f).range ↔
      (∀ i j, (g : Matrix n n S) i j ∈ f.range) ∧
        ∀ i j, (↑g⁻¹ : Matrix n n S) i j ∈ f.range := by
  refine ⟨?_, fun ⟨hg, hg'⟩ ↦ ?_⟩
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j ↦ ⟨(h : Matrix n n R) i j, ?_⟩, fun i j ↦ ⟨(↑h⁻¹ : Matrix n n R) i j, ?_⟩⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
    · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
  · choose M hM using hg
    choose N hN using hg'
    have hM' : (Matrix.of M).map f = g := Matrix.ext hM
    have hN' : (Matrix.of N).map f = ↑g⁻¹ := Matrix.ext hN
    -- The inverse equations over `R` hold after the injective map `f`.
    refine ⟨⟨Matrix.of M, Matrix.of N, Matrix.map_injective hf ?_, Matrix.map_injective hf ?_⟩,
      Units.ext hM'⟩
    · simp only [Matrix.map_mul, hM', hN', Matrix.map_one _ (map_zero f) (map_one f),
        Units.mul_inv]
    · simp only [Matrix.map_mul, hM', hN', Matrix.map_one _ (map_zero f) (map_one f),
        Units.inv_mul]

/-- *Which invertible matrices come from a field {lean}`K`* along a ring hom {lean}`f : K →+* S`:
those whose entries all lie in the range of {lean}`f`. Unlike
{name}`mem_range_map_iff_of_injective`, no condition on the inverse or injectivity of {lean}`f` is
needed because a nonzero determinant in a field is a unit. -/
theorem mem_range_map_iff {K : Type*} [Field K] {f : K →+* S} {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) f).range ↔
      ∀ i j, (g : Matrix n n S) i j ∈ f.range := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨h, rfl⟩ i j
    exact ⟨(h : Matrix n n K) i j, by rw [Matrix.GeneralLinearGroup.map_apply]⟩
  · rcases subsingleton_or_nontrivial S with _ | _
    · exact ⟨1, Subsingleton.elim _ _⟩
    choose M hM using hg
    have hM_map : (Matrix.of M).map f = (g : Matrix n n S) := Matrix.ext hM
    exact ⟨GeneralLinearGroup.mk'' (Matrix.of M) (isUnit_iff_ne_zero.mpr fun h0 ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
        (by rw [← hM_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])),
      Units.ext hM_map⟩

/-- *Which invertible matrices come from a subring* {lean}`s`: those whose entries, and whose
inverse's entries, all lie in {lean}`s`. -/
theorem mem_range_map_subtype_iff (s : Subring S) {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) s.subtype).range ↔
      (∀ i j, (g : Matrix n n S) i j ∈ s) ∧ ∀ i j, (↑g⁻¹ : Matrix n n S) i j ∈ s := by
  rw [mem_range_map_iff_of_injective s.subtype_injective, Subring.range_subtype]

/-- *Change of scalars matches invertible matrices from two subrings* $`r \subseteq R` and
$`s \subseteq S` when {lean}`f : R →+* S` carries exactly the elements of {lean}`r` into {lean}`s`,
for instance when {lean}`r` is the preimage of {lean}`s`: then {lean}`map f g` comes from {lean}`s`
exactly when {lean}`g` comes from {lean}`r`. -/
theorem map_mem_range_map_subtype_iff {f : R →+* S} {r : Subring R} {s : Subring S}
    (h : ∀ x, f x ∈ s ↔ x ∈ r) {g : GL n R} :
    Matrix.GeneralLinearGroup.map f g ∈ (Matrix.GeneralLinearGroup.map (n := n) s.subtype).range ↔
      g ∈ (Matrix.GeneralLinearGroup.map (n := n) r.subtype).range := by
  simp only [mem_range_map_subtype_iff, ← map_inv, Matrix.GeneralLinearGroup.map_apply, h]

/-- An entry of $`(x \cdot y)^{-1}` lies in an additive submonoid {lean}`s` whenever every summand
of the matrix product $`y^{-1} \cdot x^{-1}` at that entry does. -/
theorem mul_inv_entry_mem {M : Type*} [SetLike M S] [AddSubmonoidClass M S] {s : M}
    {x y : GL n S} {a b : n}
    (h : ∀ c : n, (↑y⁻¹ : Matrix n n S) a c * (↑x⁻¹ : Matrix n n S) c b ∈ s) :
    (↑(x * y)⁻¹ : Matrix n n S) a b ∈ s := by
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun c _ ↦ h c

/-- Change of scalars commutes with negation. Together with Mathlib's {name}`map_one`,
{name}`map_mul` and {name}`map_inv`, this lets subgroup constructions involving $`-1`, such as
{name (scope := "Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups")}`Subgroup.adjoinNegOne`, be
transported along {lean}`Matrix.GeneralLinearGroup.map (n := n) f`. -/
@[simp]
protected theorem map_neg (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (-g) = -Matrix.GeneralLinearGroup.map f g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- A general linear matrix maps to the identity exactly when every entry of its difference
from the identity belongs to the kernel of the scalar map. -/
theorem mem_ker_map_iff (f : R →+* S) {g : GL n R} :
    g ∈ (map f).ker ↔ ∀ i j, ((g : Matrix n n R) - 1) i j ∈ RingHom.ker f := by
  rw [MonoidHom.mem_ker, GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.sub_apply, RingHom.sub_mem_ker_iff, GeneralLinearGroup.map_apply,
    GeneralLinearGroup.coe_one, Matrix.one_apply, apply_ite f, map_one, map_zero]

/-- After change of scalars along {lean}`f`, multiplying a vector by {lean}`g` and then by $`g^{-1}`
returns it; this is Mathlib's {name}`coe_map_inv_mul_map` for vectors. Not a simp lemma:
{tactic}`simp` already proves it with {name}`Matrix.mulVec_mulVec` and {name}`coe_map_inv_mul_map`.
-/
theorem coe_map_inv_mulVec_map_mulVec (f : R →+* S) (g : GL n R) (v : n → S) :
    g.val⁻¹.map f *ᵥ (g.val.map f *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, coe_map_inv_mul_map, Matrix.one_mulVec]

/-- If {lean}`U : (Matrix ι ι K)ˣ` satisfies {lean}`M * U.val.map φ = U.val`, then left
multiplication by $`U^{-1}` intertwines $`y \mapsto M (\varphi \circ y)` with
$`y \mapsto \varphi \circ y`. -/
theorem _root_.Matrix.inv_mulVec_mulVec_comp {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K]
    (U : (Matrix ι ι K)ˣ) {M : Matrix ι ι K} {φ : K →+* K}
    (hinv : M * U.val.map φ = U.val) (y : ι → K) :
    (↑U⁻¹ : Matrix ι ι K) *ᵥ (M *ᵥ (φ ∘ y)) = φ ∘ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y) := by
  have hy : y = U.val *ᵥ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  conv_lhs => rw [hy]
  have hmap : φ ∘ (U.val *ᵥ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y)) =
      U.val.map φ *ᵥ (φ ∘ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y)) :=
    funext (φ.map_mulVec U.val _)
  rw [hmap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Units.inv_mul,
    Matrix.one_mulVec]

/-- The kernel of reduction {lean}`GL n R → GL n (R ⧸ I)`, the principal congruence level of
{lean}`I`, consists of the matrices congruent to the identity matrix entrywise modulo {lean}`I`. -/
theorem mem_ker_map_quotientMk_iff (I : Ideal R) {g : GL n R} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ↔
      ∀ i j, (g : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ I := by
  simp only [mem_ker_map_iff, Ideal.mk_ker, Matrix.sub_apply]

variable (n) in
/-- For a nonempty index type, a scalar matrix reduces to the identity modulo an ideal exactly
when its scalar is congruent to $`1` modulo that ideal. -/
theorem scalar_mem_ker_map_quotientMk_iff [Nonempty n] (I : Ideal R) (a : Rˣ) :
    scalar n a ∈ (map (Ideal.Quotient.mk I)).ker ↔ (a : R) - 1 ∈ I := by
  rw [MonoidHom.mem_ker, map_scalar, Units.ext_iff, coe_scalar, Units.val_one,
    ← (Matrix.scalar n).map_one, Matrix.scalar_inj]
  rw [Units.coe_map]
  -- The underlying monoid hom of the quotient ring hom has the same function.
  change Ideal.Quotient.mk I (a : R) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

/-- *Principal congruence levels decrease with the ideal*: $`I \le J` gives
$`\ker(\operatorname{GL} n R \to \operatorname{GL} n (R / I)) \le \ker(\operatorname{GL} n R \to \operatorname{GL} n (R / J))`.
-/
theorem ker_map_quotientMk_mono {I J : Ideal R} (h : I ≤ J) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ≤
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := fun _ hg ↦
  (mem_ker_map_quotientMk_iff J).2 fun i j ↦ h ((mem_ker_map_quotientMk_iff I).1 hg i j)

/-- *The determinants of the principal level are the units congruent to $`1`*: for a nonempty finite
index type {lean}`n`, the image under {name}`det` of
$`\ker(\operatorname{GL}_n(R) \to \operatorname{GL}_n(R / I))` is $`\ker(R^x \to (R / I)^x)`. -/
theorem map_det_ker_map_quotientMk [Nonempty n] (I : Ideal R) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker.map det =
      (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I)).ker := by
  -- `≤`: the determinant commutes with reduction; `≥`: a diagonal matrix with a single entry `u`.
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩
    rw [MonoidHom.mem_ker, ← GeneralLinearGroup.map_det, MonoidHom.mem_ker.mp hg, map_one]
  · let i : n := Classical.arbitrary n
    refine ⟨Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i u), ?_, by
      rw [TauCeti.det_diagGL, Fintype.prod_pi_mulSingle' i]⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, TauCeti.map_diagGL,
        ← map_one Matrix.GeneralLinearGroup.diagonal]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simpa using MonoidHom.mem_ker.mp hu
    · simp [hj]

/-- Change of scalars sends the unipotent matrix $`[[1, b], [0, 1]]` to the unipotent matrix
{lean}`[[1, f b], [0, 1]]`. -/
-- Not a simp lemma: Mathlib's simp lemma `upperRightHom_apply` unfolds `upperRightHom b` on the
-- left-hand side, so the `simpNF` linter rejects it.
theorem map_upperRightHom (f : R →+* S) (b : R) :
    Matrix.GeneralLinearGroup.map f (upperRightHom b) = upperRightHom (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section StrictOrdered

variable [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder S] [IsStrictOrderedRing S]

/-- A monotone change of scalars preserves and reflects positive determinant.

This characterizes membership in the positive-determinant subgroup after applying
{lean}`Matrix.GeneralLinearGroup.map (n := n) f`. Monotonicity suffices: a unit determinant cannot
map to zero. For {forward_lean}`f = algebraMap ℚ ℝ`, use
{lean}`(Rat.cast_strictMono (K := ℝ)).monotone`. -/
-- Not a simp lemma: `Matrix.mem_glpos` already rewrites membership to determinant positivity.
theorem map_mem_glpos_iff {f : R →+* S} (hf : Monotone f) {g : GL n R} :
    g.map f ∈ GLPos n S ↔ g ∈ GLPos n R := by
  rw [mem_glpos, mem_glpos, GeneralLinearGroup.map_det, Units.coe_map]
  constructor
  · intro h
    exact hf.reflect_lt (by simpa only [MonoidHom.coe_ofClass, map_zero] using h)
  · intro h
    exact lt_of_le_of_ne (by simpa using hf h.le) (Ne.symm (g.det.isUnit.map f).ne_zero)

end StrictOrdered

/-- Iterating {lean}`Matrix.GeneralLinearGroup.map (n := n) σ` {lean}`l` times equals
$`\operatorname{map}(\sigma^l)`. -/
theorem map_iterate (σ : R →+* R) (l : ℕ) (g : GL n R) :
    (map σ)^[l] g = map (σ ^ l) g := by
  induction l with
  | zero => simp [RingHom.one_def]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← MonoidHom.comp_apply, ← map_comp, ← RingHom.mul_def,
      ← pow_succ']

/-- Horizontal invertible matrices compose: if $`\sigma(G) A = B G` and $`\sigma(H) B = D H`, then
$`\sigma(H G) A = D (H G)`. -/
theorem map_mul_mul_eq_mul_mul {σ : R →+* R} {A B D G H : GL n R}
    (hG : map σ G * A = B * G) (hH : map σ H * B = D * H) :
    map σ (H * G) * A = D * (H * G) := by
  rw [map_mul, mul_assoc, hG, ← mul_assoc, hH, mul_assoc]

/-- The inverse of a horizontal invertible matrix is horizontal in the reverse direction: if
$`\sigma(G) A = B G`, then $`\sigma(G^{-1}) B = A G^{-1}`. -/
theorem map_inv_mul_eq_mul_inv {σ : R →+* R} {A B G : GL n R}
    (hG : map σ G * A = B * G) :
    map σ G⁻¹ * B = A * G⁻¹ := by
  rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, hG]

/-- Coercion to {lean}`S` of the determinant of {lean}`Matrix.GeneralLinearGroup.map f x` is
{lean}`f (x.det : R)`. -/
theorem val_det_map {S : Type*} [CommRing S] (f : R →+* S) (x : GL n R) :
    ((map f x).det : S) = f (x.det : R) := by
  simpa [Units.coe_map] using congrArg Units.val (Matrix.GeneralLinearGroup.map_det f x)

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix

section MulSemiringAction

variable (n R : Type*) [DecidableEq n] [Fintype n] (G : Type*) [Group G]

section Semiring

variable [Semiring R] [MulSemiringAction G R]

/-- A group {lean}`G` acting on a semiring {lean}`R` by ring automorphisms acts on {lean}`GL n R`
entrywise, by group automorphisms: $`g` acts by the units map of {name}`RingEquiv.mapMatrix` applied
to {lean}`MulSemiringAction.toRingEquiv G R` at $`g`.
-/
def glMapMulAut : G →* MulAut (GL n R) where
  toFun g := Units.mapEquiv (MulSemiringAction.toRingEquiv G R g).mapMatrix.toMulEquiv
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

variable {n R G}

/-- The automorphism by which {lean}`g` acts is the units map of the entrywise action of {lean}`g`.
-/
theorem glMapMulAut_apply (g : G) (x : GL n R) :
    glMapMulAut n R G g x =
      Units.map
        ((MulSemiringAction.toRingHom G R g).mapMatrix (m := n) : Matrix n n R →* Matrix n n R) x :=
  (rfl)

/-- {lean}`g` acts on an invertible matrix by acting on each entry. -/
@[simp]
theorem coe_glMapMulAut_apply (g : G) (x : GL n R) (i j : n) :
    (glMapMulAut n R G g x : Matrix n n R) i j = g • (x : Matrix n n R) i j :=
  (rfl)

end Semiring

variable {n R G} [CommRing R] [MulSemiringAction G R]

/-- Over a commutative ring, the automorphism by which {lean}`g` acts is change of scalars along the
action of {lean}`g` on {lean}`R`. -/
@[simp]
theorem toMonoidHom_glMapMulAut (g : G) :
    (glMapMulAut n R G g : GL n R →* GL n R) =
      GeneralLinearGroup.map (MulSemiringAction.toRingHom G R g) :=
  (rfl)

/-- Coercion to {lean}`R` of the determinant of {lean}`glMapMulAut n R G g x` is
{lean}`g • (x.det : R)`. -/
theorem val_det_glMapMulAut (g : G) (x : GL n R) :
    ((glMapMulAut n R G g x).det : R) = g • (x.det : R) := by
  have h : glMapMulAut n R G g x =
      GeneralLinearGroup.map (MulSemiringAction.toRingHom G R g) x :=
    DFunLike.congr_fun (toMonoidHom_glMapMulAut (n := n) (R := R) (G := G) g) x
  rw [h, Matrix.GeneralLinearGroup.val_det_map, MulSemiringAction.toRingHom_apply]

end MulSemiringAction

end TauCeti

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R] (S : Type*) [CommRing S]
  [Algebra R S]

/-- The image of an element of $`\operatorname{SL}(n, R)` in {lean}`GL n S` has determinant $`1` as
a matrix. -/
theorem det_coe_mapGL (g : SpecialLinearGroup n R) :
    ((mapGL S g : GL n S) : Matrix n n S).det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]

/-- The image of an element of $`\operatorname{SL}(n, R)` in {lean}`GL n S` has positive
determinant, when {lean}`S` is an ordered ring. -/
theorem det_coe_mapGL_pos [PartialOrder S] [IsStrictOrderedRing S] (g : SpecialLinearGroup n R) :
    0 < ((mapGL S g : GL n S) : Matrix n n S).det := by
  rw [det_coe_mapGL]
  exact one_pos

/-- The image of an element of $`\operatorname{SL}(n, R)` in {lean}`GL n S` has positive determinant
as a unit, when {lean}`S` is an ordered ring. This is the form $`0 < \det(g)` taken as a hypothesis
by Mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction")}`UpperHalfPlane.coe_smul_of_det_pos`.
-/
theorem val_det_mapGL_pos [PartialOrder S] [IsStrictOrderedRing S] (g : SpecialLinearGroup n R) :
    0 < ((mapGL S g : GL n S).det : S) := by
  rw [det_mapGL, Units.val_one]
  exact one_pos

section Int

variable {S} {T : Type*} [CommRing T]

/-- *Over $`\mathbb{Z}`, change of scalars commutes with {name}`mapGL`* along any ring hom
{lean}`f : S →+* T`, since there is only one ring hom out of $`\mathbb{Z}`. Unlike Mathlib's
{name}`Matrix.SpecialLinearGroup.map_mapGL`, this needs no algebra structure on {lean}`T` over
{lean}`S`; for instance it applies to {name}`ZMod.castHom`. -/
@[simp]
theorem map_mapGL_int (f : S →+* T) (g : SpecialLinearGroup n ℤ) :
    Matrix.GeneralLinearGroup.map f (mapGL S g) = mapGL T g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- The homomorphism form of {name}`Matrix.SpecialLinearGroup.map_mapGL_int`. -/
theorem map_comp_mapGL_int (f : S →+* T) :
    (Matrix.GeneralLinearGroup.map f).comp (mapGL (R := ℤ) (n := n) S) = mapGL T :=
  MonoidHom.ext (map_mapGL_int f)

end Int

end Matrix.SpecialLinearGroup

namespace Subgroup

open Matrix.SpecialLinearGroup in
/-- Extending a subgroup of the special linear group first to {lean}`S` and then to {lean}`T` agrees
with extending it directly to {lean}`T`. This is the subgroup form of
{name}`Matrix.SpecialLinearGroup.map_mapGL`, used for instance for integral levels extended to
$`\mathbb{Q}` and then to $`\mathbb{R}`. -/
@[simp] theorem map_mapGL {n R S T : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (G : Subgroup (Matrix.SpecialLinearGroup n R)) :
    (G.map (mapGL S)).map (Matrix.GeneralLinearGroup.map (algebraMap S T)) = G.map (mapGL T) := by
  rw [Subgroup.map_map]
  exact congrArg (Subgroup.map · G) (MonoidHom.ext fun g ↦ Matrix.SpecialLinearGroup.map_mapGL g)

end Subgroup

namespace Matrix

variable {R : Type*} [Semiring R]

/-- The inverse of an invertible horizontal matrix is horizontal in the opposite direction. -/
theorem map_inv_mul_eq_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →+* R)
    {A B : Matrix ι ι R} {G : GL ι R} (h : G.val.map σ * A = B * G.val) :
    (G⁻¹).val.map σ * B = A * (G⁻¹).val :=
  map_mul_eq_mul_of_mul_eq_one σ (Units.inv_mul G) (Units.mul_inv G) h

end Matrix
