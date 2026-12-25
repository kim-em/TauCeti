/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative algebraic $`K_1` of a two-sided ideal

Let $`I` be a two-sided ideal of an associative unital ring $`R`. The *congruence subgroup*
$`\operatorname{GL}_{\infty}(R, I)` is the kernel of reduction
$`\operatorname{GL}_{\infty}(R) \to \operatorname{GL}_{\infty}(R / I)`: the invertible matrices
congruent to the identity modulo $`I`. The *relative elementary subgroup* $`E_{\infty}(R, I)` is the
normal closure of the elementary matrices $`e_{ij}(a) = 1 + a E_{ij}` with $`a \in I`; taking the
normal closure in $`\operatorname{GL}_{\infty}(R)` or in $`E_{\infty}(R)` gives the same subgroup.
It lies in $`E_{\infty}(R) \cap \operatorname{GL}_{\infty}(R, I)`.

The *relative Whitehead lemma* identifies $`E_{\infty}(R, I)` with the commutator subgroup
$`[\operatorname{GL}_{\infty}(R, I), \operatorname{GL}_{\infty}(R)]`. If $`u \equiv 1` modulo $`I`,
every factor of Whitehead's factorization $`u \oplus u^{-1} = U(u) L(-u^{-1}) U(u) U(-1) L(1) U(-1)`
into block unipotent matrices agrees modulo $`E_{\infty}(R, I)` with the corresponding factor for
$`u = 1`, so $`u \oplus u^{-1} \in E_{\infty}(R, I)`; the commutator of $`u` with $`v` is then the
commutator of $`u \oplus u^{-1}` with $`v \oplus 1`. Conversely
$`e_{ij}(a) = [e_{ik}(a), e_{kj}(1)]` for a third index $`k`.

Consequently the *relative $`K_1`*,
$`K_1(R, I) = \operatorname{GL}_{\infty}(R, I) / E_{\infty}(R, I)`, is an abelian group, and
conjugation in $`\operatorname{GL}_{\infty}(R)` fixes its classes: relabelling the indices does not
change a class, and the class of a block sum $`u \boxplus v` is the product of the classes of $`u`
and $`v`. It is functorial in morphisms of pairs $`(R, I) \to (S, J)`, that is ring homomorphisms
$`f` with $`f(I) \subseteq J`, and maps to $`K_1(R)`. The sequence
$`K_1(R, I) \to K_1(R) \to K_1(R / I)` is exact at $`K_1(R)`: a class killed in $`K_1(R / I)` has an
elementary image, which lifts to an elementary matrix over $`R`, and correcting by that lift gives a
representative congruent to $`1`. The map $`K_1(R, I) \to K_1(R)` need not be injective, so
$`K_1(R, I)` is not defined as the kernel. For $`I = R` it is an isomorphism, and $`K_1(R, 0)` is
trivial.

## Main definitions

* {forward}`TauCeti.StableGeneralLinearGroup.congruenceSubgroup`: the congruence subgroup
  $`\operatorname{GL}_{\infty}(R, I)`.
* {forward}`TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup`: the relative elementary
  subgroup $`E_{\infty}(R, I)`.
* {forward}`TauCeti.idealAlgebraicK1`: the relative
  $`K_1(R, I) = \operatorname{GL}_{\infty}(R, I) / E_{\infty}(R, I)`, a commutative group.
* {forward}`TauCeti.idealAlgebraicK1.mk`: the class in $`K_1(R, I)` of a matrix congruent to $`1`.
* {forward}`TauCeti.idealAlgebraicK1.lift`: a homomorphism out of
  $`\operatorname{GL}_{\infty}(R, I)` trivial on $`E_{\infty}(R, I)` descends to $`K_1(R, I)`.
* {forward}`TauCeti.idealAlgebraicK1.toAlgebraicK1`: the forgetful map $`K_1(R, I) \to K_1(R)`.
* {forward}`TauCeti.idealAlgebraicK1.map`: functoriality in morphisms of pairs.

## Main results

* {forward}`TauCeti.StableGeneralLinearGroup.of_mem_congruenceSubgroup_iff`: an invertible matrix
  lies in $`\operatorname{GL}_{\infty}(R, I)` exactly when it is entrywise congruent to the identity
  modulo $`I`.
* {forward}`TauCeti.StableGeneralLinearGroup.ker_map`: the kernel of
  $`\operatorname{GL}_{\infty}(R) \to \operatorname{GL}_{\infty}(S)` along any ring homomorphism
  $`f` is $`\operatorname{GL}_{\infty}(R, \ker f)`.
* {forward}`TauCeti.StableGeneralLinearGroup.inv_map_mul_map_mem_relativeElementarySubgroup`: ring
  homomorphisms which agree modulo $`J` agree on $`E_{\infty}` modulo $`E_{\infty}(\cdot, J)`.
* {forward}`TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup_eq_map_normalClosure`:
  $`E_{\infty}(R, I)` is also the normal closure in $`E_{\infty}(R)`.
* {forward (full := TauCeti.StableGeneralLinearGroup.commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup)}`StableGeneralLinearGroup.commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup`:
  the relative Whitehead lemma
  $`[\operatorname{GL}_{\infty}(R, I), \operatorname{GL}_{\infty}(R)] = E_{\infty}(R, I)`.
* {forward}`TauCeti.idealAlgebraicK1.mk_mul_mul_inv`,
  {forward}`TauCeti.idealAlgebraicK1.mk_reindexGL`,
  {forward}`TauCeti.idealAlgebraicK1.mk_blockSumGL`: conjugation and relabelling fix the classes of
  $`K_1(R, I)`, and block sum is multiplication.
* {forward}`TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map`: exactness of
  $`K_1(R, \ker f) \to K_1(R) \to K_1(S)` at $`K_1(R)` for a surjective ring homomorphism $`f`, and
  {forward}`TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map_mk'` for the quotient map
  $`R \to R / I`.
* {forward}`TauCeti.idealAlgebraicK1.toAlgebraicK1_bijective_top`,
  {forward}`TauCeti.idealAlgebraicK1.instSubsingletonBot`: $`K_1(R, R) \cong K_1(R)` and
  $`K_1(R, 0) = 0`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Relative Whitehead Lemma 2.1, Definition 2.2 and
  Proposition 2.3.
* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §4.
-/

public section

noncomputable section

open Matrix TwoSidedIdeal

open scoped commutatorElement

namespace TauCeti

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

namespace StableGeneralLinearGroup

/-! ### The congruence subgroup -/

/-- The image in $`\operatorname{GL}_{\infty}(R)` of an invertible matrix lies in the kernel of the
homomorphism induced by a ring homomorphism {lean}`f` exactly when the matrix is entrywise congruent
to the identity modulo the kernel of {lean}`f`. -/
theorem of_mem_ker_map_iff (f : R →+* S) {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ (map f).ker ↔
      ∀ i j, (u : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ ker f := by
  rw [MonoidHom.mem_ker, map_of, (of_injective n).eq_iff' (map_one _), Units.ext_iff,
    ← Matrix.ext_iff]
  simp [mem_ker, sub_eq_zero, Matrix.one_apply, apply_ite f]

/-- The *congruence subgroup* $`\operatorname{GL}_{\infty}(R, I)` of a two-sided ideal {lean}`I`:
the kernel of the reduction $`\operatorname{GL}_{\infty}(R) \to \operatorname{GL}_{\infty}(R / I)`.
-/
def congruenceSubgroup (I : TwoSidedIdeal R) : Subgroup (StableGeneralLinearGroup R) :=
  (map I.ringCon.mk').ker

variable {I J : TwoSidedIdeal R}

/-- An element of $`\operatorname{GL}_{\infty}(R)` lies in $`\operatorname{GL}_{\infty}(R, I)`
exactly when it reduces to the identity modulo {lean}`I`. -/
@[simp]
theorem mem_congruenceSubgroup_iff {x : StableGeneralLinearGroup R} :
    x ∈ congruenceSubgroup I ↔ map I.ringCon.mk' x = 1 :=
  MonoidHom.mem_ker

instance (I : TwoSidedIdeal R) : (congruenceSubgroup I).Normal :=
  MonoidHom.normal_ker _

/-- An invertible matrix lies in $`\operatorname{GL}_{\infty}(R, I)` exactly when it is entrywise
congruent to the identity modulo {lean}`I`. -/
theorem of_mem_congruenceSubgroup_iff {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ congruenceSubgroup I ↔
      ∀ i j, (u : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
  rw [congruenceSubgroup, of_mem_ker_map_iff, ker_ringCon_mk']

/-- An invertible matrix indexed by a finite type, enumerated along {lean}`e`, lies in
$`\operatorname{GL}_{\infty}(R, I)` exactly when it is entrywise congruent to the identity modulo
{lean}`I`. -/
theorem ofEquiv_mem_congruenceSubgroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (e : ι ≃ Fin k) {u : GL ι R} :
    ofEquiv R e u ∈ congruenceSubgroup I ↔
      ∀ i j, (u : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ I := by
  rw [ofEquiv_apply, of_mem_congruenceSubgroup_iff]
  exact ⟨fun h i j ↦ by simpa [Matrix.one_apply] using h (e i) (e j),
    fun h i j ↦ by simpa [Matrix.one_apply] using h (e.symm i) (e.symm j)⟩

/-- Relabelling the indices along {lean}`e : Fin m ≃ Fin n` does not change whether an invertible
matrix lies in $`\operatorname{GL}_{\infty}(R, I)`. -/
theorem of_reindexGL_mem_congruenceSubgroup_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    {u : GL (Fin m) R} :
    of R n (e.reindexGL R u) ∈ congruenceSubgroup I ↔ of R m u ∈ congruenceSubgroup I := by
  rw [← ofEquiv_apply, ofEquiv_mem_congruenceSubgroup_iff, of_mem_congruenceSubgroup_iff]

/-- The block sum $`u \boxplus v` of invertible matrices congruent to the identity modulo {lean}`I`
lies in $`\operatorname{GL}_{\infty}(R, I)`. -/
theorem of_blockSumGL_mem_congruenceSubgroup {m n : ℕ} {u : GL (Fin m) R} {v : GL (Fin n) R}
    (hu : of R m u ∈ congruenceSubgroup I) (hv : of R n v ∈ congruenceSubgroup I) :
    of R (m + n) (blockSumGL R (u, v)) ∈ congruenceSubgroup I := by
  rw [of_blockSumGL]
  exact mul_mem hu ((of_reindexGL_mem_congruenceSubgroup_iff _).2 (by rwa [of_stabilizeGL]))

/-- The kernel of the homomorphism
$`\operatorname{GL}_{\infty}(R) \to \operatorname{GL}_{\infty}(S)` induced by a ring homomorphism
{lean}`f` is the congruence subgroup of the kernel of {lean}`f`. -/
theorem ker_map (f : R →+* S) : (map f).ker = congruenceSubgroup (ker f) := by
  ext x
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_ker_map_iff, of_mem_congruenceSubgroup_iff]

/-- The congruence subgroup grows with the ideal. -/
theorem congruenceSubgroup_mono (h : I ≤ J) : congruenceSubgroup I ≤ congruenceSubgroup J := by
  intro x hx
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_congruenceSubgroup_iff] at hx ⊢
  exact fun i j ↦ h (hx i j)

/-- Only the identity is congruent to the identity modulo the zero ideal. -/
@[simp]
theorem congruenceSubgroup_bot : congruenceSubgroup (⊥ : TwoSidedIdeal R) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  simp only [of_mem_congruenceSubgroup_iff, mem_bot, sub_eq_zero] at hx
  have hu : u = 1 := Units.ext (Matrix.ext hx)
  simp [hu]

/-- Every element is congruent to the identity modulo the unit ideal. -/
@[simp]
theorem congruenceSubgroup_top : congruenceSubgroup (⊤ : TwoSidedIdeal R) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  exact of_mem_congruenceSubgroup_iff.2 fun _ _ ↦ trivial

/-- A morphism of pairs $`(R, I) \to (S, J)` carries $`\operatorname{GL}_{\infty}(R, I)` into
$`\operatorname{GL}_{\infty}(S, J)`. -/
theorem map_congruenceSubgroup_le {J : TwoSidedIdeal S} (f : R →+* S) (h : I ≤ J.comap f) :
    (congruenceSubgroup I).map (map f) ≤ congruenceSubgroup J := by
  refine Subgroup.map_le_iff_le_comap.2 fun x hx ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_congruenceSubgroup_iff] at hx
  rw [Subgroup.mem_comap, map_of, of_mem_congruenceSubgroup_iff]
  intro i j
  simpa [Matrix.one_apply, apply_ite f] using (mem_comap f).1 (h (hx i j))

/-! ### The relative elementary subgroup -/

/-- The *relative elementary subgroup* $`E_{\infty}(R, I)`: the normal closure in
$`\operatorname{GL}_{\infty}(R)` of the elementary matrices $`e_{ij}(a)` with $`a \in I`. By
{forward}`TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup_eq_map_normalClosure` it is
also the normal closure in $`E_{\infty}(R)`. -/
def relativeElementarySubgroup (I : TwoSidedIdeal R) : Subgroup (StableGeneralLinearGroup R) :=
  Subgroup.normalClosure {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g}

/-- The relative elementary subgroup is the normal closure of the elementary matrices with
parameters in {lean}`I`. -/
theorem relativeElementarySubgroup_def :
    relativeElementarySubgroup I =
      Subgroup.normalClosure {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g} :=
  (rfl)

instance (I : TwoSidedIdeal R) : (relativeElementarySubgroup I).Normal :=
  Subgroup.normalClosure_normal

/-- $`E_{\infty}(R, I)` is contained in a normal subgroup exactly when every elementary matrix with
parameter in {lean}`I` is. -/
theorem relativeElementarySubgroup_le_iff {H : Subgroup (StableGeneralLinearGroup R)} [H.Normal] :
    relativeElementarySubgroup I ≤ H ↔ ∀ p, ∀ a ∈ I, stableTransvection p a ∈ H := by
  rw [relativeElementarySubgroup, ← Subgroup.normalClosure_subset_iff]
  constructor
  · exact fun h p a ha ↦ h ⟨p, a, ha, rfl⟩
  · rintro h _ ⟨p, a, ha, rfl⟩
    exact h p a ha

/-- An elementary matrix $`e_{ij}(a)` with $`a \in I` lies in $`E_{\infty}(R, I)`. -/
theorem stableTransvection_mem_relativeElementarySubgroup (p : {p : ℕ × ℕ // p.1 ≠ p.2})
    {a : R} (ha : a ∈ I) : stableTransvection p a ∈ relativeElementarySubgroup I :=
  Subgroup.subset_normalClosure ⟨p, a, ha, rfl⟩

/-- An elementary matrix of finite size with parameter in {lean}`I` lies in $`E_{\infty}(R, I)`. -/
theorem of_transvectionUnit_mem_relativeElementarySubgroup {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a : R} (ha : a ∈ I) : of R n (transvectionUnit hij a) ∈ relativeElementarySubgroup I := by
  rw [← stableTransvection_eq_of ⟨(i, j), Fin.val_injective.ne hij⟩ a i.isLt j.isLt]
  exact stableTransvection_mem_relativeElementarySubgroup _ ha

/-- The relative elementary subgroup grows with the ideal. -/
theorem relativeElementarySubgroup_mono (h : I ≤ J) :
    relativeElementarySubgroup I ≤ relativeElementarySubgroup J :=
  relativeElementarySubgroup_le_iff.2 fun p _ ha ↦
    stableTransvection_mem_relativeElementarySubgroup p (h ha)

/-- Relative elementary matrices are stably elementary. -/
theorem relativeElementarySubgroup_le_elementarySubgroup :
    relativeElementarySubgroup I ≤ elementarySubgroup R :=
  relativeElementarySubgroup_le_iff.2 fun p a _ ↦ stableTransvection_mem_elementarySubgroup p a

/-- Relative elementary matrices are congruent to the identity. -/
theorem relativeElementarySubgroup_le_congruenceSubgroup :
    relativeElementarySubgroup I ≤ congruenceSubgroup I := by
  refine relativeElementarySubgroup_le_iff.2 fun p a ha ↦ ?_
  have ha' : I.ringCon.mk' a = 0 := by rwa [← mem_ker, ker_ringCon_mk']
  rw [mem_congruenceSubgroup_iff, map_stableTransvection, ha', stableTransvection_zero]

/-- For the zero ideal, the relative elementary subgroup is trivial. -/
@[simp]
theorem relativeElementarySubgroup_bot : relativeElementarySubgroup (⊥ : TwoSidedIdeal R) = ⊥ :=
  eq_bot_iff.2 <| relativeElementarySubgroup_le_iff.2 fun p a ha ↦ by
    rw [(mem_bot (R := R)).1 ha, stableTransvection_zero]
    exact one_mem _

/-- For the unit ideal, the relative elementary subgroup is the stable elementary subgroup. -/
@[simp]
theorem relativeElementarySubgroup_top :
    relativeElementarySubgroup (⊤ : TwoSidedIdeal R) = elementarySubgroup R := by
  refine le_antisymm relativeElementarySubgroup_le_elementarySubgroup fun x hx ↦ ?_
  obtain ⟨n, u, hu, rfl⟩ := mem_elementarySubgroup_iff.1 hx
  refine (TauCeti.elementarySubgroup_le_iff
    (H := (relativeElementarySubgroup ⊤).comap (of R n))).2 (fun i j hij a ↦ ?_) hu
  exact of_transvectionUnit_mem_relativeElementarySubgroup hij trivial

/-- A morphism of pairs $`(R, I) \to (S, J)` carries $`E_{\infty}(R, I)` into $`E_{\infty}(S, J)`.
-/
theorem map_relativeElementarySubgroup_le {J : TwoSidedIdeal S} (f : R →+* S)
    (h : I ≤ J.comap f) :
    (relativeElementarySubgroup I).map (map f) ≤ relativeElementarySubgroup J := by
  refine Subgroup.map_le_iff_le_comap.2 (relativeElementarySubgroup_le_iff.2 fun p a ha ↦ ?_)
  rw [Subgroup.mem_comap, map_stableTransvection]
  exact stableTransvection_mem_relativeElementarySubgroup p ((mem_comap f).1 (h ha))

/-- *Ring homomorphisms which agree modulo an ideal agree on $`E_{\infty}` modulo the relative
elementary subgroup.* If $`\varphi a - \psi a \in J` for every $`a`, then for every stably
elementary {lean}`x`, the quotient $`\varphi(x)^{-1} \psi(x)` lies in $`E_{\infty}(S, J)`. -/
theorem inv_map_mul_map_mem_relativeElementarySubgroup {φ ψ : R →+* S} {J : TwoSidedIdeal S}
    (h : ∀ a, φ a - ψ a ∈ J) {x : StableGeneralLinearGroup R} (hx : x ∈ elementarySubgroup R) :
    (map φ x)⁻¹ * map ψ x ∈ relativeElementarySubgroup J := by
  -- The elements `y` with `φ(y) ≡ ψ(y)` modulo `E_∞(S, J)` form the subgroup `H`, whose
  -- membership is by definition the equality of the two classes in `GL_∞(S) ⧸ E_∞(S, J)`.
  let q := QuotientGroup.mk' (relativeElementarySubgroup J)
  let H := MonoidHom.eqLocus (q.comp (map φ)) (q.comp (map ψ))
  have hH (y : StableGeneralLinearGroup R) :
      y ∈ H ↔ (map φ y)⁻¹ * map ψ y ∈ relativeElementarySubgroup J :=
    QuotientGroup.eq
  obtain ⟨n, u, hu, rfl⟩ := mem_elementarySubgroup_iff.1 hx
  refine (hH _).1 <|
    (TauCeti.elementarySubgroup_le_iff (H := H.comap (of R n))).2 (fun i j hij a ↦ ?_) hu
  -- On the stable transvection `e_{ij}(a)`, the quotient is `e_{ij}(ψ a - φ a)`.
  rw [Subgroup.mem_comap, hH, ← stableTransvection_eq_of ⟨(i, j), Fin.val_injective.ne hij⟩ a
    i.isLt j.isLt, map_stableTransvection, map_stableTransvection, stableTransvection_inv,
    ← stableTransvection_add]
  exact stableTransvection_mem_relativeElementarySubgroup _
    (by rw [neg_add_eq_sub, ← neg_sub]; exact neg_mem (h a))

/-- The normal closure defining $`E_{\infty}(R, I)` may be taken in $`E_{\infty}(R)` instead of
$`\operatorname{GL}_{\infty}(R)`: on each finite stage, conjugation by an element of
$`\operatorname{GL}_{\infty}(R)` is conjugation by an element of $`E_{\infty}(R)`. -/
theorem relativeElementarySubgroup_eq_map_normalClosure :
    relativeElementarySubgroup I =
      (Subgroup.normalClosure ((elementarySubgroup R).subtype ⁻¹'
        {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g})).map (elementarySubgroup R).subtype := by
  -- By definition, `relativeElementarySubgroup` is the closure of the conjugates of its generators.
  refine le_antisymm ((Subgroup.closure_le _).2 fun x hx ↦ ?_)
    (Subgroup.map_le_iff_le_comap.2 (Subgroup.normalClosure_le_normal
      fun _ hx ↦ Subgroup.subset_normalClosure hx))
  obtain ⟨t, ⟨p, a, ha, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
  obtain ⟨g, rfl⟩ := isConj_iff.1 hc
  obtain ⟨e, he, hge⟩ := exists_mem_elementarySubgroup_forall_mul_mul_inv_eq g
    (max p.val.1 p.val.2 + 1)
  have ht : (⟨_, stableTransvection_mem_elementarySubgroup p a⟩ : elementarySubgroup R) ∈
      Subgroup.normalClosure ((elementarySubgroup R).subtype ⁻¹'
        {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g}) :=
    Subgroup.subset_normalClosure ⟨p, a, ha, rfl⟩
  refine ⟨_, Subgroup.normalClosure_normal.conj_mem _ ht ⟨e, he⟩, ?_⟩
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [stableTransvection_eq_of (n := max p.val.1 p.val.2 + 1) p a (by omega) (by omega)]
  exact hge _

/-! ### The relative Whitehead lemma -/

/-- A reindexed elementary matrix with parameter in {lean}`I` lies in $`E_{\infty}(R, I)`. -/
private theorem ofEquiv_transvectionUnit_mem_relativeElementarySubgroup {m : Type*} [Fintype m]
    [DecidableEq m] {n : ℕ} (e : m ≃ Fin n) {a b : m} (hab : a ≠ b) {c : R} (hc : c ∈ I) :
    ofEquiv R e (transvectionUnit hab c) ∈ relativeElementarySubgroup I := by
  rw [ofEquiv_apply, Equiv.reindexGL_transvectionUnit]
  exact of_transvectionUnit_mem_relativeElementarySubgroup _ hc

/-- An upper block unipotent matrix whose block has entries in {lean}`I` is relative elementary
after reindexing and stabilization. -/
theorem ofEquiv_upperBlockGL_mem_relativeElementarySubgroup {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] {n : ℕ} (e : m ⊕ k ≃ Fin n)
    {X : Matrix m k R} (hX : ∀ i j, X i j ∈ I) :
    ofEquiv R e (upperBlockGL X) ∈ relativeElementarySubgroup I := by
  refine mem_of_forall_single_mem (φ := fun Z ↦ ofEquiv R e (upperBlockGL Z))
    (fun Y Z ↦ by rw [upperBlockGL_add, map_mul]) fun a b ↦ ?_
  rw [upperBlockGL_single]
  exact ofEquiv_transvectionUnit_mem_relativeElementarySubgroup e _ (hX a b)

/-- A lower block unipotent matrix whose block has entries in {lean}`I` is relative elementary
after reindexing and stabilization. -/
theorem ofEquiv_lowerBlockGL_mem_relativeElementarySubgroup {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] {n : ℕ} (e : m ⊕ k ≃ Fin n)
    {X : Matrix k m R} (hX : ∀ i j, X i j ∈ I) :
    ofEquiv R e (lowerBlockGL X) ∈ relativeElementarySubgroup I := by
  refine mem_of_forall_single_mem (φ := fun Z ↦ ofEquiv R e (lowerBlockGL Z))
    (fun Y Z ↦ by rw [lowerBlockGL_add, map_mul]) fun a b ↦ ?_
  rw [lowerBlockGL_single]
  exact ofEquiv_transvectionUnit_mem_relativeElementarySubgroup e _ (hX a b)

/-- *Whitehead's matrix of a congruence matrix is relative elementary.* If {lean}`u` is congruent to
the identity modulo {lean}`I`, then $`u \oplus u^{-1}` lies in $`E_{\infty}(R, I)`. -/
theorem ofEquiv_fromBlocksGL_inv_mem_relativeElementarySubgroup {n : ℕ} {u : GL (Fin n) R}
    (hu : of R n u ∈ congruenceSubgroup I) :
    ofEquiv R finSumFinEquiv (fromBlocksGL (u, u⁻¹)) ∈ relativeElementarySubgroup I := by
  let q := (QuotientGroup.mk' (relativeElementarySubgroup I)).comp
    (ofEquiv R (finSumFinEquiv (m := n) (n := n)))
  -- Two matrices agree under `q` when their quotient is relative elementary.
  have hq {x y} (h : ofEquiv R finSumFinEquiv (x * y⁻¹) ∈ relativeElementarySubgroup I) :
      q x = q y :=
    QuotientGroup.eq_iff_div_mem.2 (by rwa [← map_div, div_eq_mul_inv])
  -- Block unipotent matrices with congruent blocks agree modulo `E_∞(R, I)`.
  have hU {X Y : Matrix (Fin n) (Fin n) R} (h : ∀ i j, X i j - Y i j ∈ I) :
      q (upperBlockGL X) = q (upperBlockGL Y) :=
    hq <| by
      rw [upperBlockGL_inv, ← upperBlockGL_add, ← sub_eq_add_neg]
      exact ofEquiv_upperBlockGL_mem_relativeElementarySubgroup finSumFinEquiv h
  have hL {X Y : Matrix (Fin n) (Fin n) R} (h : ∀ i j, X i j - Y i j ∈ I) :
      q (lowerBlockGL X) = q (lowerBlockGL Y) :=
    hq <| by
      rw [lowerBlockGL_inv, ← lowerBlockGL_add, ← sub_eq_add_neg]
      exact ofEquiv_lowerBlockGL_mem_relativeElementarySubgroup finSumFinEquiv h
  have hu' : of R n u⁻¹ ∈ congruenceSubgroup I := by
    rw [map_inv]
    exact inv_mem hu
  rw [of_mem_congruenceSubgroup_iff] at hu hu'
  have hneg (i j : Fin n) : (-(↑u⁻¹ : Matrix (Fin n) (Fin n) R)) i j -
      (-1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
    rw [Matrix.neg_apply, Matrix.neg_apply, neg_sub_neg, ← neg_sub]
    exact neg_mem (hu' i j)
  -- Compare Whitehead's factorization of `u ⊕ u⁻¹` with that of `1 ⊕ 1⁻¹ = 1`.
  have h1 := fromBlocksGL_inv_eq_upperBlockGL_mul (1 : GL (Fin n) R)
  rw [inv_one, Units.val_one, ← Prod.one_eq_mk, map_one] at h1
  have hq1 : q (fromBlocksGL (u, u⁻¹)) = 1 := by
    rw [fromBlocksGL_inv_eq_upperBlockGL_mul]
    simp only [map_mul, hU hu, hL hneg]
    simp only [← map_mul, ← h1, map_one]
  exact (QuotientGroup.eq_one_iff _).1 hq1

/-- *Relative Whitehead lemma.* The commutator of an element of $`\operatorname{GL}_{\infty}(R, I)`
with any element of $`\operatorname{GL}_{\infty}(R)` lies in $`E_{\infty}(R, I)`. -/
theorem commutatorElement_mem_relativeElementarySubgroup {g : StableGeneralLinearGroup R}
    (hg : g ∈ congruenceSubgroup I) (h : StableGeneralLinearGroup R) :
    ⁅g, h⁆ ∈ relativeElementarySubgroup I := by
  obtain ⟨n, u, v, rfl, rfl⟩ := exists_of₂ g h
  -- The image of a matrix `w` of size `n` is that of `w ⊕ 1` of size `n + n`.
  have hblock (w : GL (Fin n) R) :
      of R n w = ofEquiv R finSumFinEquiv (fromBlocksGL (w, (1 : GL (Fin n) R))) := by
    rw [ofEquiv_apply, ← stabilizeGL_eq_reindexGL_fromBlocksGL, of_stabilizeGL]
  have hc : ⁅fromBlocksGL (u, u⁻¹), fromBlocksGL (v, (1 : GL (Fin n) R))⁆ =
      fromBlocksGL (⁅u, v⁆, 1) := by
    rw [← map_commutatorElement]
    simp [commutatorElement_def]
  have hu := ofEquiv_fromBlocksGL_inv_mem_relativeElementarySubgroup hg
  rw [← map_commutatorElement, hblock, ← hc, map_commutatorElement]
  exact Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top _))

/-- *Relative Whitehead lemma* (Weibel III.2.1). The relative elementary subgroup
$`E_{\infty}(R, I)` is the commutator subgroup
$`[\operatorname{GL}_{\infty}(R, I), \operatorname{GL}_{\infty}(R)]`. -/
theorem commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup :
    ⁅congruenceSubgroup I, ⊤⁆ = relativeElementarySubgroup I := by
  refine le_antisymm (Subgroup.commutator_le.2 fun g hg h _ ↦
    commutatorElement_mem_relativeElementarySubgroup hg h)
    (relativeElementarySubgroup_le_iff.2 fun ⟨(i, j), hij⟩ a ha ↦ ?_)
  -- `e_{ij}(a) = ⁅e_{ik}(a), e_{kj}(1)⁆` for the index `k = i + j + 1`.
  have hik : i ≠ i + j + 1 := by omega
  have hkj : i + j + 1 ≠ j := by omega
  rw [← mul_one a, ← commutatorElement_stableTransvection hik hkj hij]
  exact Subgroup.commutator_mem_commutator
    (relativeElementarySubgroup_le_congruenceSubgroup
      (stableTransvection_mem_relativeElementarySubgroup _ ha)) (Subgroup.mem_top _)

/-- The commutator subgroup of $`\operatorname{GL}_{\infty}(R, I)` lies in $`E_{\infty}(R, I)`. -/
theorem commutator_congruenceSubgroup_le_relativeElementarySubgroup :
    ⁅congruenceSubgroup I, congruenceSubgroup I⁆ ≤ relativeElementarySubgroup I :=
  (Subgroup.commutator_mono le_rfl le_top).trans
    commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup.le

end StableGeneralLinearGroup

/-! ### Relative $`K_1` -/

open StableGeneralLinearGroup

variable (I : TwoSidedIdeal R)

/-- The *relative algebraic $`K_1`* of a two-sided ideal {lean}`I`: the quotient
$`K_1(R, I) = \operatorname{GL}_{\infty}(R, I) / E_{\infty}(R, I)` of the congruence subgroup by the
relative elementary subgroup. It is a commutative group by the relative Whitehead lemma. -/
abbrev idealAlgebraicK1 : Type _ :=
  congruenceSubgroup I ⧸ (relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I)

namespace idealAlgebraicK1

/-- $`K_1(R, I)` is commutative: the commutator subgroup of $`\operatorname{GL}_{\infty}(R, I)` lies
in $`E_{\infty}(R, I)`. -/
instance instCommGroup : CommGroup (idealAlgebraicK1 I) where
  __ := QuotientGroup.Quotient.group _
  mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2
    (Subgroup.map_le_iff_le_comap.1 ((congruenceSubgroup I).map_subtype_commutator.trans_le
      commutator_congruenceSubgroup_le_relativeElementarySubgroup))).is_comm.comm

/-- The class in $`K_1(R, I)` of an element of $`\operatorname{GL}_{\infty}(R, I)`. -/
def mk : congruenceSubgroup I →* idealAlgebraicK1 I :=
  QuotientGroup.mk' _

/-- The coercion of $`\operatorname{GL}_{\infty}(R, I)` into the quotient $`K_1(R, I)` is the
quotient map {name}`mk`. -/
@[simp]
theorem coe_eq_mk (g : congruenceSubgroup I) : (g : idealAlgebraicK1 I) = mk I g :=
  (rfl)

variable {I}

/-- Every class in $`K_1(R, I)` is the class of an element of $`\operatorname{GL}_{\infty}(R, I)`.
-/
theorem mk_surjective : Function.Surjective (mk I) :=
  QuotientGroup.mk'_surjective _

/-- The class of an element of $`\operatorname{GL}_{\infty}(R, I)` is trivial exactly when it is
relative elementary. -/
@[simp]
theorem mk_eq_one_iff {g : congruenceSubgroup I} :
    mk I g = 1 ↔ (g : StableGeneralLinearGroup R) ∈ relativeElementarySubgroup I :=
  (QuotientGroup.eq_one_iff g).trans Subgroup.mem_subgroupOf

/-- Two elements of $`\operatorname{GL}_{\infty}(R, I)` have the same class in $`K_1(R, I)` exactly
when they differ by a relative elementary matrix. -/
theorem mk_eq_mk_iff {g h : congruenceSubgroup I} :
    mk I g = mk I h ↔
      (g : StableGeneralLinearGroup R)⁻¹ * h ∈ relativeElementarySubgroup I :=
  QuotientGroup.eq.trans Subgroup.mem_subgroupOf

/-- Every class in $`K_1(R, I)` is the class of an invertible matrix of finite size which is
congruent to the identity modulo {lean}`I`. -/
theorem exists_mk_of (x : idealAlgebraicK1 I) :
    ∃ (n : ℕ) (u : GL (Fin n) R) (hu : of R n u ∈ congruenceSubgroup I), mk I ⟨_, hu⟩ = x := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := mk_surjective x
  obtain ⟨n, u, rfl⟩ := exists_of g
  exact ⟨n, u, hg, rfl⟩

/-- *Conjugation invariance*: conjugation in $`\operatorname{GL}_{\infty}(R)` does not change the
class in $`K_1(R, I)` of an element of $`\operatorname{GL}_{\infty}(R, I)`. -/
theorem mk_mul_mul_inv {g : StableGeneralLinearGroup R} (hg : g ∈ congruenceSubgroup I)
    (h : StableGeneralLinearGroup R) :
    mk I ⟨h * g * h⁻¹, (inferInstance : (congruenceSubgroup I).Normal).conj_mem g hg h⟩ =
      mk I ⟨g, hg⟩ := by
  -- `(h g h⁻¹)⁻¹ g` is the inverse of the commutator of `g⁻¹ ∈ GL_∞(R, I)` and `h`.
  rw [mk_eq_mk_iff]
  simpa only [commutatorElement_def, _root_.mul_inv_rev, inv_inv, mul_assoc] using
    inv_mem (commutatorElement_mem_relativeElementarySubgroup (inv_mem hg) h)

/-- *Relabelling the indices does not change the class in $`K_1(R, I)`*: for
{lean}`e : Fin m ≃ Fin n`, the reindexed matrix is conjugate to the original one by a permutation
matrix. -/
theorem mk_reindexGL {m n : ℕ} (e : Fin m ≃ Fin n) {u : GL (Fin m) R}
    (hu : of R m u ∈ congruenceSubgroup I) :
    mk I ⟨of R n (e.reindexGL R u), (of_reindexGL_mem_congruenceSubgroup_iff e).2 hu⟩ =
      mk I ⟨of R m u, hu⟩ := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e
  rw [← mk_mul_mul_inv hu (of R m (permutationGL e))]
  congr 2
  rw [← map_inv, ← map_mul, ← map_mul, permutationGL_mul_mul_inv]

/-- *Block sum is multiplication in $`K_1(R, I)`*: the class of $`u \boxplus v` is the product of
the classes of {lean}`u` and {lean}`v`. -/
@[simp]
theorem mk_blockSumGL {m n : ℕ} {u : GL (Fin m) R} {v : GL (Fin n) R}
    (hu : of R m u ∈ congruenceSubgroup I) (hv : of R n v ∈ congruenceSubgroup I) :
    mk I ⟨of R (m + n) (blockSumGL R (u, v)), of_blockSumGL_mem_congruenceSubgroup hu hv⟩ =
      mk I ⟨of R m u, hu⟩ * mk I ⟨of R n v, hv⟩ := by
  -- `u ⊞ v = (u ⊞ 1)(1 ⊞ v)`, where `1 ⊞ v` relabels the stabilization of `v`.
  simp only [← of_stabilizeGL (Nat.le_add_right n m) v]
  rw [← mk_reindexGL (finAddFlip : Fin (n + m) ≃ Fin (m + n)), ← map_mul]
  exact congrArg (mk I) (Subtype.ext (of_blockSumGL u v))

/-- Two homomorphisms out of $`K_1(R, I)` agree when they agree on the classes of
$`\operatorname{GL}_{\infty}(R, I)`. -/
@[ext 1200]
theorem hom_ext {G : Type*} [Monoid G] {φ ψ : idealAlgebraicK1 I →* G}
    (h : φ.comp (mk I) = ψ.comp (mk I)) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ h

/-- A homomorphism out of $`\operatorname{GL}_{\infty}(R, I)` which is trivial on
$`E_{\infty}(R, I)` descends to $`K_1(R, I)`. -/
def lift {G : Type*} [Monoid G] (φ : congruenceSubgroup I →* G)
    (hφ : ∀ g : congruenceSubgroup I,
      (g : StableGeneralLinearGroup R) ∈ relativeElementarySubgroup I → φ g = 1) :
    idealAlgebraicK1 I →* G :=
  QuotientGroup.lift _ φ fun g hg ↦ MonoidHom.mem_ker.2 (hφ g (Subgroup.mem_subgroupOf.1 hg))

/-- The descended homomorphism sends the class of {lean}`g` to {lean}`φ g`. -/
@[simp]
theorem lift_mk {G : Type*} [Monoid G] (φ : congruenceSubgroup I →* G)
    (hφ : ∀ g : congruenceSubgroup I,
      (g : StableGeneralLinearGroup R) ∈ relativeElementarySubgroup I → φ g = 1)
    (g : congruenceSubgroup I) : lift φ hφ (mk I g) = φ g :=
  (rfl)

variable (I) in
/-- The forgetful homomorphism $`K_1(R, I) \to K_1(R)`, induced by the inclusion
$`\operatorname{GL}_{\infty}(R, I) \subseteq \operatorname{GL}_{\infty}(R)`. -/
def toAlgebraicK1 : idealAlgebraicK1 I →* AlgebraicK1 R :=
  lift (Group.Abelianization.of.comp (congruenceSubgroup I).subtype) fun _ hg ↦
    AlgebraicK1.of_eq_one_iff.2 (relativeElementarySubgroup_le_elementarySubgroup hg)

/-- The forgetful map sends the class of $`g \in \operatorname{GL}_{\infty}(R, I)` to the class of
{lean}`g` in $`K_1(R)`. -/
@[simp]
theorem toAlgebraicK1_mk (g : congruenceSubgroup I) :
    toAlgebraicK1 I (mk I g) = Group.Abelianization.of (g : StableGeneralLinearGroup R) :=
  (rfl)

/-- The class of $`g \in \operatorname{GL}_{\infty}(R, I)` dies in $`K_1(R)` exactly when {lean}`g`
is stably elementary. -/
theorem toAlgebraicK1_mk_eq_one_iff {g : congruenceSubgroup I} :
    toAlgebraicK1 I (mk I g) = 1 ↔
      (g : StableGeneralLinearGroup R) ∈ StableGeneralLinearGroup.elementarySubgroup R := by
  rw [toAlgebraicK1_mk, AlgebraicK1.of_eq_one_iff]

/-- *Exactness of $`K_1(R, I) \to K_1(R) \to K_1(S)` at $`K_1(R)`* for a surjective ring
homomorphism {lean}`f` with kernel $`I`: a class of $`K_1(R)` dies in $`K_1(S)` exactly when it
comes from $`K_1(R, I)`. -/
theorem mulExact_toAlgebraicK1_map {f : R →+* S} (hf : Function.Surjective f) :
    Function.MulExact (toAlgebraicK1 (ker f)) (AlgebraicK1.map f) := by
  intro y
  constructor
  · -- The image of `x` is elementary; correct `x` by an elementary lift of that image.
    intro hy
    obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of _ y
    rw [AlgebraicK1.map_of, AlgebraicK1.of_eq_one_iff,
      ← map_elementarySubgroup_eq_of_surjective f hf] at hy
    obtain ⟨e, he, hex⟩ := hy
    have hxe : x * e⁻¹ ∈ congruenceSubgroup (ker f) := by
      rw [← ker_map, MonoidHom.mem_ker, map_mul, map_inv, hex, mul_inv_cancel]
    have he1 : Group.Abelianization.of e = 1 := AlgebraicK1.of_eq_one_iff.2 he
    exact ⟨mk _ ⟨_, hxe⟩, by simp [he1]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨g, hg⟩, rfl⟩ := mk_surjective z
    rw [← ker_map, MonoidHom.mem_ker] at hg
    simp [hg]

/-- *Exactness of $`K_1(R, I) \to K_1(R) \to K_1(R / I)` at $`K_1(R)`.* -/
theorem mulExact_toAlgebraicK1_map_mk' :
    Function.MulExact (toAlgebraicK1 I) (AlgebraicK1.map I.ringCon.mk') := by
  have h := mulExact_toAlgebraicK1_map I.ringCon.mk'_surjective
  rwa [ker_ringCon_mk'] at h

/-- $`K_1(R, 0)` is trivial. -/
instance instSubsingletonBot : Subsingleton (idealAlgebraicK1 (⊥ : TwoSidedIdeal R)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, rfl⟩ := mk_surjective x
  obtain ⟨⟨h, hh⟩, rfl⟩ := mk_surjective y
  rw [congruenceSubgroup_bot, Subgroup.mem_bot] at hg hh
  subst hg hh
  rfl

/-- For the unit ideal, the forgetful map $`K_1(R, R) \to K_1(R)` is an isomorphism. -/
theorem toAlgebraicK1_bijective_top :
    Function.Bijective (toAlgebraicK1 (⊤ : TwoSidedIdeal R)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := mk_surjective x
    rw [toAlgebraicK1_mk_eq_one_iff, ← relativeElementarySubgroup_top] at hx
    exact mk_eq_one_iff.2 hx
  · obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of _ y
    exact ⟨mk _ ⟨x, by simp⟩, toAlgebraicK1_mk _⟩

/-! ### Functoriality -/

variable {J : TwoSidedIdeal S} {K : TwoSidedIdeal T}

/-- The homomorphism $`K_1(R, I) \to K_1(S, J)` induced by a morphism of pairs, a ring homomorphism
{lean}`f` with $`f(I) \subseteq J`. -/
def map (f : R →+* S) (h : I ≤ J.comap f) : idealAlgebraicK1 I →* idealAlgebraicK1 J :=
  QuotientGroup.map _ _
    (((StableGeneralLinearGroup.map f).comp (congruenceSubgroup I).subtype).codRestrict _
      fun g ↦ map_congruenceSubgroup_le f h ⟨g, g.property, rfl⟩)
    fun g hg ↦ map_relativeElementarySubgroup_le f h ⟨g, Subgroup.mem_subgroupOf.1 hg, rfl⟩

/-- The induced map sends the class of {lean}`g` to the class of its image in
$`\operatorname{GL}_{\infty}(S, J)`. -/
@[simp]
theorem map_mk (f : R →+* S) (h : I ≤ J.comap f) (g : congruenceSubgroup I) :
    map f h (mk I g) = mk J ⟨StableGeneralLinearGroup.map f g,
      map_congruenceSubgroup_le f h ⟨g, g.property, rfl⟩⟩ :=
  (rfl)

/-- The identity ring homomorphism induces the identity of $`K_1(R, I)`. -/
@[simp]
theorem map_id : map (RingHom.id R) (fun _ hx ↦ (mem_comap _).2 hx) =
    MonoidHom.id (idealAlgebraicK1 I) := by
  refine hom_ext (MonoidHom.ext fun g ↦ ?_)
  simp

/-- The induced maps on relative $`K_1` compose according to the ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    map (g.comp f) (fun _ hx ↦ (mem_comap _).2 ((mem_comap g).1 (hg ((mem_comap f).1 (hf hx))))) =
      (map g hg).comp (map f hf) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp

/-- The forgetful map to $`K_1` is natural in morphisms of pairs. -/
@[simp]
theorem toAlgebraicK1_map (f : R →+* S) (h : I ≤ J.comap f) (x : idealAlgebraicK1 I) :
    toAlgebraicK1 J (map f h x) = AlgebraicK1.map f (toAlgebraicK1 I x) := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  simp

end idealAlgebraicK1

end TauCeti
