/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices over the finite adeles, place by place

Let $`R` be a Dedekind domain with fraction field $`K` and finite adele ring
$`\mathbb{A}^f = \mathbb{A}^f[R, K]`, and let $`\iota` be a finite index type of size $`n`. A matrix
over $`\mathbb{A}^f` has a component in $`M_n(K_v)` at every finite place $`v`, obtained by applying
the projection {name}`IsDedekindDomain.FiniteAdeleRing.proj` (for $`K`, at the place $`v`) to its
entries, and it is determined by these components. This file places a matrix of $`M_n(K_v)`, or of
$`\operatorname{GL}_n(K_v)`, at the single place $`v`:
{forward}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL` applied to $`K`, $`v` and $`g` is the
element of $`\operatorname{GL}_n(\mathbb{A}^f)` with component $`g` at $`v` and $`1` at every other
place. It is the matrix counterpart of Mathlib's
{name}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion`, which does the same for $`n = 1`, and it
is a continuous injective group homomorphism onto the elements of
$`\operatorname{GL}_n(\mathbb{A}^f)` trivial away from $`v`.

These are the local factors from which elements of adelic groups supported at finitely many places
are built, such as the embedding of $`\operatorname{GL}_n(E_w)` in the finite adelic unitary group
of a CM field $`E` at a split place $`w`
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic")}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`).
Elements of $`\operatorname{GL}_n(\mathbb{A}^f)` whose components commute at every place commute
({forward}`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_commute_map_proj`), in particular
elements trivial at complementary sets of places
({forward}`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`).

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionMatrix` applied to $`K` and $`v`: the
  multiplicative map $`M_n(K_v) \to M_n(\mathbb{A}^f)` placing a matrix at $`v`, with the identity
  matrix at the other places.
* {forward}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL` applied to $`K` and $`v`: the
  induced group homomorphism $`\operatorname{GL}_n(K_v) \to \operatorname{GL}_n(\mathbb{A}^f)`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.matrix_ext`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.generalLinearGroup_ext`: matrices over $`\mathbb{A}^f`,
  and elements of $`\operatorname{GL}_n(\mathbb{A}^f)`, are determined by their components.
* {forward}`IsDedekindDomain.FiniteAdeleRing.map_proj_ofAdicCompletionGL_self`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.map_proj_ofAdicCompletionGL_of_ne`: the components of
  {forward}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL` applied to $`K`, $`v` and $`g`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.range_ofAdicCompletionGL`: its range is the set of
  elements of $`\operatorname{GL}_n(\mathbb{A}^f)` whose components away from $`v` are $`1`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_injective`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.continuous_ofAdicCompletionGL`: it is injective and
  continuous.
* {forward}`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_commute_map_proj`: two elements of
  $`\operatorname{GL}_n(\mathbb{A}^f)` commute when their components commute at every place.
* {forward}`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`: two elements of
  $`\operatorname{GL}_n(\mathbb{A}^f)` commute when at every place one of them has component $`1`.

## References

* A. Weil, _Basic Number Theory_, Chapter IV, §1.
* V. Platonov and A. Rapinchuk, _Algebraic Groups and Number Theory_, Academic Press (1994),
  §5.1.
-/

public section
noncomputable section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-! ### Components of matrices over the finite adeles -/

/-- *Matrices over the finite adeles are determined by their components*: two matrices whose
images under the projection to $`K_v` agree at every finite place $`v` are equal. -/
theorem matrix_ext {m n : Type*} {X Y : Matrix m n (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R, X.map (proj K v) = Y.map (proj K v)) : X = Y :=
  Matrix.ext fun i j ↦ FiniteAdeleRing.ext K fun v ↦ by
    simpa using congr_fun₂ (h v) i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element of $`\operatorname{GL}_n(\mathbb{A}^f)` is determined by its components at the finite
places. -/
theorem generalLinearGroup_ext {g h : GL ι (FiniteAdeleRing R K)}
    (H : ∀ v : HeightOneSpectrum R, Matrix.GeneralLinearGroup.map (proj K v).toRingHom g =
      Matrix.GeneralLinearGroup.map (proj K v).toRingHom h) : g = h := by
  refine Units.ext <| Matrix.ext fun i j ↦ ext K fun v ↦ ?_
  simpa using congrArg (fun x : GL ι (v.adicCompletion K) ↦ x.val i j) (H v)

/-- Two elements of $`\operatorname{GL}_n(\mathbb{A}^f)` *commute when their components commute at
every place*. -/
theorem commute_of_forall_commute_map_proj {x y : GL ι (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R,
      Commute (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x)
        (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) y)) : Commute x y :=
  generalLinearGroup_ext fun v ↦ by
    -- `generalLinearGroup_ext` reads components through `(proj K v).toRingHom`, which factors
    -- through `ContinuousAlgHom.toAlgHom`; no rewrite lemma (not even `AlgHom.toRingHom_eq_coe`)
    -- turns it into the `RingHomClass` coercion used here, but the two are definitionally equal.
    change GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (x * y) =
      GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (y * x)
    rw [map_mul, map_mul]
    exact (h v).eq

/-- Two elements of $`\operatorname{GL}_n(\mathbb{A}^f)` *commute when at every place one of them
has component $`1`*, for instance two elements trivial away from two different places. -/
theorem commute_of_forall_map_proj_eq_one_or {x y : GL ι (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x = 1 ∨
        GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) y = 1) : Commute x y :=
  commute_of_forall_commute_map_proj fun v ↦ by
    rcases h v with hv | hv
    · rw [hv]
      exact Commute.one_left _
    · rw [hv]
      exact Commute.one_right _

/-! ### Matrices placed at a single place -/

omit [Fintype ι] in
/-- The component at a place {lean}`u` of the matrix {lean}`(A - 1).map (single K v) + 1`. -/
private theorem map_proj_sub_one_map_single_add_one (u v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    ((A - 1).map (single K v) + 1).map (proj K u) = (A - 1).map (proj K u ∘ single K v) + 1 := by
  rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_map]

omit [Fintype ι] in
/-- The component at {lean}`v` of the matrix {lean}`(A - 1).map (single K v) + 1` is {lean}`A`. -/
private theorem map_proj_sub_one_map_single_add_one_self (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    ((A - 1).map (single K v) + 1).map (proj K v) = A := by
  rw [map_proj_sub_one_map_single_add_one, (leftInverse_proj_single v).comp_eq_id, Matrix.map_id,
    sub_add_cancel]

omit [Fintype ι] in
/-- The component at $`u \ne v` of the matrix {lean}`(A - 1).map (single K v) + 1` is $`1`. -/
private theorem map_proj_sub_one_map_single_add_one_of_ne {u v : HeightOneSpectrum R}
    (h : u ≠ v) (A : Matrix ι ι (v.adicCompletion K)) :
    ((A - 1).map (single K v) + 1).map (proj K u) = 1 := by
  rw [map_proj_sub_one_map_single_add_one, add_eq_right]
  ext i j
  simp [single_apply_of_ne h]

variable (K) in
/-- The matrix over the finite adeles with *component $`A` at the place {lean}`v`* and the identity
matrix at every other place, as a multiplicative map $`M_n(K_v) \to M_n(\mathbb{A}^f)`. Its entries
are $`\operatorname{single}(K, v, A(i, j) - \delta(i, j)) + \delta(i, j)`. -/
def ofAdicCompletionMatrix (v : HeightOneSpectrum R) :
    Matrix ι ι (v.adicCompletion K) →* Matrix ι ι (FiniteAdeleRing R K) where
  toFun A := (A - 1).map (single K v) + 1
  map_one' := by simp
  map_mul' A B := matrix_ext fun u ↦ by
    rw [← RingHom.coe_coe (proj K u), Matrix.map_mul, RingHom.coe_coe]
    rcases eq_or_ne u v with rfl | hu
    · simp only [map_proj_sub_one_map_single_add_one_self]
    · simp only [map_proj_sub_one_map_single_add_one_of_ne hu, one_mul]

/-- The entries of {lean}`ofAdicCompletionMatrix K v A` are
$`\operatorname{single}(K, v, A(i, j) - \delta(i, j)) + \delta(i, j)`. -/
theorem ofAdicCompletionMatrix_apply (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    ofAdicCompletionMatrix K v A = (A - 1).map (single K v) + 1 :=
  (rfl)

/-- The component of {lean}`ofAdicCompletionMatrix K v A` at {lean}`v` is {lean}`A`. -/
@[simp]
theorem map_proj_ofAdicCompletionMatrix_self (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    (ofAdicCompletionMatrix K v A).map (proj K v) = A :=
  map_proj_sub_one_map_single_add_one_self v A

/-- The component of {lean}`ofAdicCompletionMatrix K v A` at a place $`u \ne v` is the identity
matrix. -/
@[simp]
theorem map_proj_ofAdicCompletionMatrix_of_ne {u v : HeightOneSpectrum R} (h : u ≠ v)
    (A : Matrix ι ι (v.adicCompletion K)) :
    (ofAdicCompletionMatrix K v A).map (proj K u) = 1 :=
  map_proj_sub_one_map_single_add_one_of_ne h A

variable (K) in
/-- The element of $`\operatorname{GL}_n(\mathbb{A}^f)` with *component $`g` at the place {lean}`v`*
and $`1` at every other place, as a group homomorphism
$`\operatorname{GL}_n(K_v) \to \operatorname{GL}_n(\mathbb{A}^f)`: the units of
{lean}`ofAdicCompletionMatrix (ι := ι) K v`. -/
def ofAdicCompletionGL (v : HeightOneSpectrum R) :
    GL ι (v.adicCompletion K) →* GL ι (FiniteAdeleRing R K) :=
  Units.map (ofAdicCompletionMatrix K v)

/-- The matrix underlying {lean}`ofAdicCompletionGL K v g` is
{lean}`ofAdicCompletionMatrix K v (g : Matrix ι ι (v.adicCompletion K))`. -/
@[simp]
theorem coe_ofAdicCompletionGL (v : HeightOneSpectrum R) (g : GL ι (v.adicCompletion K)) :
    (ofAdicCompletionGL K v g : Matrix ι ι (FiniteAdeleRing R K)) =
      ofAdicCompletionMatrix K v g :=
  (rfl)

/-- The component of {lean}`ofAdicCompletionGL K v g` at {lean}`v` is {lean}`g`. -/
@[simp]
theorem map_proj_ofAdicCompletionGL_self (v : HeightOneSpectrum R)
    (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (ofAdicCompletionGL K v g) = g :=
  GeneralLinearGroup.ext fun i j ↦ by
    simpa using congr_fun₂ (map_proj_ofAdicCompletionMatrix_self (K := K) v g.val) i j

/-- The component of {lean}`ofAdicCompletionGL K v g` at a place $`u \ne v` is $`1`. -/
@[simp]
theorem map_proj_ofAdicCompletionGL_of_ne {u v : HeightOneSpectrum R} (h : u ≠ v)
    (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.map (proj K u : _ →+* u.adicCompletion K) (ofAdicCompletionGL K v g) = 1 :=
  GeneralLinearGroup.ext fun i j ↦ by
    simpa using congr_fun₂ (map_proj_ofAdicCompletionMatrix_of_ne (K := K) h g.val) i j

/-- The projection to the component at {lean}`v` is a left inverse of
{lean}`ofAdicCompletionGL (ι := ι) K v`. -/
theorem leftInverse_map_proj_ofAdicCompletionGL (v : HeightOneSpectrum R) :
    Function.LeftInverse (GeneralLinearGroup.map (n := ι) (proj K v : _ →+* v.adicCompletion K))
      (ofAdicCompletionGL K v) :=
  map_proj_ofAdicCompletionGL_self v

/-- {lean}`ofAdicCompletionGL (ι := ι) K v` is injective. -/
theorem ofAdicCompletionGL_injective (v : HeightOneSpectrum R) :
    Function.Injective (ofAdicCompletionGL (ι := ι) K v) :=
  (leftInverse_map_proj_ofAdicCompletionGL v).injective

/-- *The range of {lean}`ofAdicCompletionGL (ι := ι) K v`* is the set of elements of
$`\operatorname{GL}_n(\mathbb{A}^f)` whose component at every place other than {lean}`v` is $`1`. -/
theorem range_ofAdicCompletionGL (v : HeightOneSpectrum R) :
    Set.range (ofAdicCompletionGL (ι := ι) K v) =
      {x | ∀ u ≠ v, GeneralLinearGroup.map (proj K u : _ →+* u.adicCompletion K) x = 1} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x,
    generalLinearGroup_ext fun u ↦ ?_⟩⟩
  · rintro ⟨g, rfl⟩ u hu
    exact map_proj_ofAdicCompletionGL_of_ne hu g
  · -- As in `commute_of_forall_commute_map_proj`: pass from `(proj K u).toRingHom` to the
    -- definitionally equal `RingHomClass` coercion, for which no rewrite lemma exists.
    change GeneralLinearGroup.map (proj K u : FiniteAdeleRing R K →+* u.adicCompletion K) _ =
      GeneralLinearGroup.map (proj K u : _ →+* u.adicCompletion K) x
    rcases eq_or_ne u v with rfl | hu
    · exact map_proj_ofAdicCompletionGL_self u _
    · rw [map_proj_ofAdicCompletionGL_of_ne hu, hx u hu]

/-- {lean}`ofAdicCompletionMatrix (ι := ι) K v` is continuous. -/
@[fun_prop]
theorem continuous_ofAdicCompletionMatrix (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletionMatrix (ι := ι) K v) :=
  ((continuous_id.sub continuous_const).matrix_map (single K v).continuous).add continuous_const

/-- {lean}`ofAdicCompletionGL (ι := ι) K v` is continuous. -/
@[fun_prop]
theorem continuous_ofAdicCompletionGL (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletionGL (ι := ι) K v) :=
  Continuous.units_map _ (continuous_ofAdicCompletionMatrix v)

end IsDedekindDomain.FiniteAdeleRing
