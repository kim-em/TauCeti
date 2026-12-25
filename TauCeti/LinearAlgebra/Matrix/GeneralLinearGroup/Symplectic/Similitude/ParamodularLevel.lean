/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
-- Non-public, used only in the proofs: spans of `algebraMap` images, lattice stabilisers,
-- `Sum.swap` of `inl` and `inr`, lifting an invertible matrix along an injective ring map, and the
-- inversion and base change of the similitude identity `γ J γᵀ = c • J`.
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Data.Sum.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# The paramodular level subgroup $`K(t)` of the symplectic similitude group

Let $`R` be a commutative ring with an algebra map to a commutative ring $`K` (in practice a field
containing $`R`, such as $`\mathbb{Q}_x \supseteq \mathbb{Z}_x`), $`t \in R`, and $`i \in l`. The
*paramodular lattice* $`L_t \subseteq K^{l \oplus l}` ({forward}`TauCeti.GSp.paramodularLattice`) is
the $`R`-submodule of the vectors whose coordinates lie in $`R`, the $`\operatorname{inr}(i)`-th one
in $`tR`:

```
L_t = R ⊕ ⋯ ⊕ R ⊕ tR ⊕ R ⊕ ⋯ ⊕ R        (tR in the place inr i).
```

The *paramodular level subgroup* $`K(t) \subseteq \operatorname{GSp}(l \oplus l, K)`
({forward}`TauCeti.GSp.paramodularLevel`) is the stabiliser of $`L_t` among the similitudes whose
multiplier is (the image of) a unit of $`R`. For a prime $`x`, $`R = \mathbb{Z}_x`,
$`K = \mathbb{Q}_x`, $`t = x^n` and {forward_lean}`l = Fin 2` this is the local paramodular group
$`K(x^n)` of $`\operatorname{GSp}_4(\mathbb{Q}_x)`; for $`R = \mathbb{Z}`, $`K = \mathbb{Q}` and
$`t = N`, its elements of multiplier $`1` form the global paramodular group of level $`N`, the
stabiliser in $`\operatorname{Sp}_4(\mathbb{Q})` of
$`\mathbb{Z} \oplus \mathbb{Z} \oplus \mathbb{Z} \oplus N\mathbb{Z}`. In modularity lifting for
$`\operatorname{GSp}_4` at minimal level, the paramodular group of level $`x` is the local level at
a prime $`x` where the residual representation has unipotent monodromy of rank one.

Entrywise ({forward}`TauCeti.GSp.mem_paramodularLevel_iff_apply_mem`), $`\gamma \in K(t)` exactly
when its multiplier is a unit of $`R` and, writing $`R` for the image of $`R` in $`K`,

* every entry except $`\gamma_{\operatorname{inl}(i), \operatorname{inr}(i)}` lies in $`R`, and
  $`t \gamma_{\operatorname{inl}(i), \operatorname{inr}(i)} \in R`;
* the $`\operatorname{inr}(i)`-th row and the $`\operatorname{inl}(i)`-th column lie in $`tR` off
  the diagonal.

For {forward_lean}`l = Fin 2` and $`i = 1`, the coordinates being ordered
$`\operatorname{inl}(0), \operatorname{inl}(1), \operatorname{inr}(0), \operatorname{inr}(1)`, this
is the familiar shape

```
⎛ R   tR  R   R    ⎞
⎜ R   R   R   t⁻¹R ⎟
⎜ R   tR  R   R    ⎟
⎝ tR  tR  tR  R    ⎠.
```

The column condition is stability of $`L_t`; the row condition is stability of the dual lattice of
$`L_t` for the standard alternating form, which follows because a similitude with unit multiplier
carries dual lattices to dual lattices. The proof reads it off the inverse
$`\gamma^{-1} = -c^{-1} J \gamma^T J`.

Two comparisons with the integral group $`\operatorname{GSp}(l \oplus l, R)`, along an injective
{name}`algebraMap`:

* The paramodular group meets $`\operatorname{GSp}(l \oplus l, R)` in the similitudes whose
  $`\operatorname{inr}(i)`-th row and $`\operatorname{inl}(i)`-th column are divisible by $`t` off
  the diagonal ({forward}`TauCeti.GSp.map_mem_paramodularLevel_iff`). When $`t` generates the kernel
  of a ring homomorphism $`f \colon R \to_{+*} k` to a field, this is the Klingen level $`\Pi(f)`
  ({forward}`TauCeti.GSp.comap_paramodularLevel_eq_klingenLevel`): the row condition follows from
  the column condition because the Klingen parabolic stabilises the orthogonal hyperplane
  ({name}`TauCeti.GSp.apply_inr_eq_zero_of_mem_klingenParabolic`). So
  $`K(x) \cap \operatorname{GSp}_4(\mathbb{Z}_x)` is the Klingen parahoric $`\Pi(x)`.
* For a unit $`t`, $`K(t)` is $`\operatorname{GSp}(l \oplus l, R)` itself
  ({forward}`TauCeti.GSp.paramodularLevel_eq_range_map_of_isUnit`). Conversely, if $`t` becomes a
  unit in $`K` (for a field $`K`, if $`t \ne 0`), the group $`K(t)` is contained in
  $`\operatorname{GSp}(l \oplus l, R)` only when $`t` is a unit of $`R`
  ({forward}`TauCeti.GSp.paramodularLevel_le_range_map_iff`): otherwise the Siegel unipotent element
  with entry $`t^{-1}` in place $`(\operatorname{inl}(i), \operatorname{inr}(i))` lies in $`K(t)`
  but not in $`\operatorname{GSp}(l \oplus l, R)`.

## Main definitions

* {forward}`TauCeti.GSp.paramodularLattice`: the lattice $`L_t`.
* {forward}`TauCeti.GSp.paramodularLevel`: the paramodular level subgroup $`K(t)`.

## Main results

* {forward}`TauCeti.GSp.mem_paramodularLattice_iff`,
  {forward}`TauCeti.GSp.mem_paramodularLevel_iff`: membership.
* {forward}`TauCeti.GSp.mem_paramodularLevel_iff_apply_mem`: the entrywise description of $`K(t)`.
* {forward}`TauCeti.GSp.map_mem_paramodularLevel_iff`:
  $`K(t) \cap \operatorname{GSp}(l \oplus l, R)` by divisibility of entries.
* {forward}`TauCeti.GSp.comap_paramodularLevel_eq_klingenLevel`:
  $`K(t) \cap \operatorname{GSp}(l \oplus l, R) = \Pi(f)` when $`\ker f = (t)`.
* {forward}`TauCeti.GSp.paramodularLevel_eq_range_map_of_isUnit`,
  {forward}`TauCeti.GSp.paramodularLevel_le_range_map_iff`:
  $`K(t) = \operatorname{GSp}(l \oplus l, R)` for a unit $`t`, and
  $`K(t) \subseteq \operatorname{GSp}(l \oplus l, R)` only then.

## References

* B. Roberts and R. Schmidt, _Local newforms for GSp(4)_, Lecture Notes in Math. 1918, Springer
  (2007): the paramodular groups $`K(\mathfrak{p}^n)` of $`\operatorname{GSp}_4` over a
  nonarchimedean local field.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020); arXiv:1907.08691, §§5.1–5.2: the paramodular level
  at the ramified primes of type $`U_1` in the minimal tame level.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

namespace GSp

variable {l : Type*} [DecidableEq l] [Fintype l]
variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

/-! ### The paramodular lattice -/

/-- The *paramodular lattice* $`L_t = R \oplus \cdots \oplus tR \oplus \cdots \oplus R` of
$`K^{l \oplus l}`: the vectors whose coordinates lie in (the image of) {lean}`R`, the
$`\operatorname{inr}(i)`-th one in $`tR`. -/
def paramodularLattice (t : R) (i : l) : Submodule R (l ⊕ l → K) :=
  Submodule.pi Set.univ fun k ↦
    R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) k

variable {K}

omit [Fintype l] in
/-- *Membership in $`L_t`*: the coordinates lie in {lean}`R`, the $`\operatorname{inr}(i)`-th one in
$`tR`. -/
@[simp]
theorem mem_paramodularLattice_iff {t : R} {i : l} {v : l ⊕ l → K} :
    v ∈ paramodularLattice K t i ↔
      (∀ k, k ≠ Sum.inr i → v k ∈ (algebraMap R K).range) ∧
        v (Sum.inr i) ∈ R ∙ algebraMap R K t := by
  simp only [paramodularLattice, Submodule.mem_pi, Set.mem_univ, true_imp_iff]
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, by simpa using h (Sum.inr i)⟩, fun ⟨h, hi⟩ k ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h k)
    exact ⟨r, by simpa [Pi.mulSingle_eq_of_ne hk, Algebra.smul_def] using hr⟩
  · by_cases hk : k = Sum.inr i
    · subst hk
      simpa using hi
    · obtain ⟨r, hr⟩ := h k hk
      exact Submodule.mem_span_singleton.2 ⟨r, by simp [Pi.mulSingle_eq_of_ne hk,
        Algebra.smul_def, hr]⟩

/-- *Stability of $`L_t` under a matrix, entrywise*: writing $`d` for the coordinate weights of
$`L_t` ({lean}`t` at $`\operatorname{inr}(i)`, $`1` elsewhere), $`A L_t \subseteq L_t` exactly when
$`d_b A_{ab} \in R d_a`. -/
private theorem forall_mulVec_mem_paramodularLattice_iff {t : R} {i : l}
    (A : Matrix (l ⊕ l) (l ⊕ l) K) :
    (∀ v ∈ paramodularLattice K t i, A *ᵥ v ∈ paramodularLattice K t i) ↔
      ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b * A a b ∈
        R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a := by
  set d : l ⊕ l → K := Pi.mulSingle (Sum.inr i) (algebraMap R K t)
  have hL (v : l ⊕ l → K) : v ∈ paramodularLattice K t i ↔ ∀ k, v k ∈ R ∙ d k := by
    simp [paramodularLattice, Submodule.mem_pi, d]
  simp only [hL]
  refine ⟨fun h a b ↦ ?_, fun h v hv a ↦ ?_⟩
  · -- Test on the generator `d_b e_b` of `L_t`.
    have hv : ∀ k, (Pi.single b (d b) : l ⊕ l → K) k ∈ R ∙ d k := by
      intro k
      by_cases hk : k = b
      · subst hk
        simp
      · simp [Pi.single_eq_of_ne hk]
    simpa [mul_comm] using h _ hv a
  · choose r hr using fun k ↦ Submodule.mem_span_singleton.1 (hv k)
    rw [Matrix.mulVec, dotProduct]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← hr k, mul_smul_comm, mul_comm]
    exact Submodule.smul_mem _ _ (h a k)

/-- The inverse of a similitude with multiplier {lean}`u` has multiplier $`u^{-1}`. -/
private theorem inv_mul_J_mul_transpose_eq {γ : GSp l K} {u : Rˣ}
    (hu : ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) :
    (((γ⁻¹ : GSp l K) : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        (((γ⁻¹ : GSp l K) : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ =
      algebraMap R K ↑u⁻¹ • J l K := by
  simpa using mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one
    (c := Units.map (algebraMap R K : R →* K) u) (Units.inv_mul (γ : GL (l ⊕ l) K)) hu

/-! ### The paramodular level subgroup -/

variable (K) in
/-- The *paramodular level subgroup* $`K(t)` of $`\operatorname{GSp}(l \oplus l, K)`: the
similitudes $`\gamma` whose multiplier is (the image of) a unit of {lean}`R` and which stabilise the
paramodular lattice, $`\gamma L_t = L_t`: the preimage of the units of {lean}`R` under the
multiplier, met with the stabiliser of $`L_t`. For $`R = \mathbb{Z}_x`, $`K = \mathbb{Q}_x`,
$`t = x^n` and {forward_lean}`l = Fin 2` this is the local paramodular group $`K(x^n)` of
$`\operatorname{GSp}_4(\mathbb{Q}_x)`. -/
noncomputable def paramodularLevel (t : R) (i : l) : Subgroup (GSp l K) :=
  haveI : Nonempty l := ⟨i⟩
  (Units.map (algebraMap R K : R →* K)).range.comap (multiplier l K) ⊓
    (MulAction.stabilizer (GL (l ⊕ l) K) (paramodularLattice K t i)).comap (GSp l K).subtype

/-- *Membership in $`K(t)`*: the multiplier is a unit of {lean}`R`, and $`\gamma L_t = L_t`, that
is, $`\gamma v \in L_t \leftrightarrow v \in L_t` for every vector $`v`. -/
@[simp]
theorem mem_paramodularLevel_iff {t : R} {i : l} {γ : GSp l K} :
    γ ∈ paramodularLevel K t i ↔
      (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      ∀ v, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) *ᵥ v ∈ paramodularLattice K t i ↔
        v ∈ paramodularLattice K t i := by
  have : Nonempty l := ⟨i⟩
  refine Subgroup.mem_inf.trans (and_congr ?_ ?_)
  · rw [Subgroup.mem_comap, MonoidHom.mem_range]
    exact exists_congr fun u ↦ eq_comm.trans (multiplier_eq_iff.trans (by simp))
  · -- `γ L_t = L_t`, read at the vectors `γ v`.
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, SetLike.ext_iff]
    have hmem (x : l ⊕ l → K) := Submodule.mem_pointwise_smul_iff_inv_smul_mem
      (g := (GSp l K).subtype γ) (N := paramodularLattice K t i) (x := x)
    refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · simpa [Units.smul_def] using ((hmem _).symm.trans (h ((γ : GL (l ⊕ l) K) • v))).symm
    · exact (hmem v).trans ((h _).symm.trans (by simp [Units.smul_def, Matrix.mulVec_mulVec]))

/-! ### The entrywise description -/

/-- The entries of the inverse of a similitude whose multiplier is a unit of {lean}`R`: since
$`\gamma^{-1} = -c^{-1} J \gamma^T J`, the entry $`\gamma^{-1}_{ab}` lies in every
{lean}`R`-submodule containing $`\gamma_{\operatorname{swap}(b), \operatorname{swap}(a)}`. -/
private theorem mul_inv_apply_mem {γ : GSp l K} {u : Rˣ}
    (hu : ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K)
    (S : Submodule R K) {a b : l ⊕ l} (c : K)
    (h : c * ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.swap b) (Sum.swap a) ∈ S) :
    c * ((γ⁻¹ : GSp l K) : GL (l ⊕ l) K).val a b ∈ S := by
  rcases isEmpty_or_nonempty l with hl | hl
  · exact isEmptyElim a
  have hc : multiplier l K γ = Units.map (algebraMap R K : R →* K) u :=
    multiplier_eq_iff.2 (by simpa using hu)
  rw [coe_inv_eq_neg_smul_J_mul_transpose_mul_J, hc, Matrix.smul_apply,
    J_mul_transpose_mul_J_apply]
  rcases a with x | x <;> rcases b with y | y <;>
    simpa [Algebra.smul_def, mul_left_comm] using S.smul_mem (-↑u⁻¹ : R) h

/-- $`K(t)` through two lattice conditions on {lean}`γ`: stability of $`L_t` (with weights $`d`),
and stability of its dual lattice (with weights $`d \circ \operatorname{swap}`), which is the
stability of $`L_t` under $`\gamma^{-1}`. -/
private theorem mem_paramodularLevel_iff_weights {t : R} {i : l} {γ : GSp l K} :
    γ ∈ paramodularLevel K t i ↔
      (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      (∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b *
          ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈
        R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a) ∧
      ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap a) *
          ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈
        R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) (Sum.swap b) := by
  refine ⟨fun hγ' ↦ ?_, fun ⟨⟨u, hu⟩, hα, hβ⟩ ↦ mem_paramodularLevel_iff.2 ⟨⟨u, hu⟩,
    fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ (forall_mulVec_mem_paramodularLattice_iff _).2 hα v hv⟩⟩⟩
  · obtain ⟨⟨u, hu⟩, hγ⟩ := mem_paramodularLevel_iff.1 hγ'
    have hγinv := (mem_paramodularLevel_iff.1 (inv_mem hγ')).2
    refine ⟨⟨u, hu⟩, (forall_mulVec_mem_paramodularLattice_iff _).1 fun v hv ↦ (hγ v).2 hv,
      fun a b ↦ ?_⟩
    -- `γ⁻¹` stabilises `L_t`, and `γ = (γ⁻¹)⁻¹`.
    simpa using mul_inv_apply_mem (inv_mul_J_mul_transpose_eq hu) _ _
      ((forall_mulVec_mem_paramodularLattice_iff _).1
        (fun v hv ↦ (hγinv v).2 hv) (Sum.swap b) (Sum.swap a))
  · -- The dual condition on `γ` says that `γ⁻¹` stabilises `L_t`, and `v = γ⁻¹ (γ v)`.
    have hinv : ∀ v ∈ paramodularLattice K t i,
        ((γ⁻¹ : GSp l K) : GL (l ⊕ l) K).val *ᵥ v ∈ paramodularLattice K t i :=
      (forall_mulVec_mem_paramodularLattice_iff _).2 fun a b ↦ mul_inv_apply_mem hu _ _ (by
        simpa using hβ (Sum.swap b) (Sum.swap a))
    simpa [Matrix.mulVec_mulVec, Subgroup.coe_inv] using hinv _ hv

omit [Fintype l] [DecidableEq l] in
/-- The dual lattice condition on {lean}`A`, with weights $`d \circ \operatorname{swap}`, is the
lattice condition on the matrix $`(A_{\operatorname{swap}(b), \operatorname{swap}(a)})_{ab}`, which
exchanges the $`\operatorname{inr}(i)`-th row and the $`\operatorname{inl}(i)`-th column of
{lean}`A`. -/
private theorem forall_swap_mul_mem_iff {d : l ⊕ l → K} {A : Matrix (l ⊕ l) (l ⊕ l) K} :
    (∀ a b, d (Sum.swap a) * A a b ∈ R ∙ d (Sum.swap b)) ↔
      ∀ a b, d b * A (Sum.swap b) (Sum.swap a) ∈ R ∙ d a :=
  ⟨fun h a b ↦ by simpa using h (Sum.swap b) (Sum.swap a),
    fun h a b ↦ by simpa using h (Sum.swap b) (Sum.swap a)⟩

omit [Fintype l] in
/-- The lattice condition $`d_b A_{ab} \in R d_a` gives the entries of {lean}`A` outside the
$`\operatorname{inr}(i)`-th column, the $`\operatorname{inr}(i)`-th row and the corner entry of the
entrywise shape of $`K(t)`. -/
private theorem apply_mem_of_forall_mul_mem {t : R} {i : l} {A : Matrix (l ⊕ l) (l ⊕ l) K}
    (hα : ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b * A a b ∈
      R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a) :
    (∀ a b, b ≠ Sum.inr i → A a b ∈ (algebraMap R K).range) ∧
      (∀ b, b ≠ Sum.inr i → A (Sum.inr i) b ∈ R ∙ algebraMap R K t) ∧
      algebraMap R K t * A (Sum.inl i) (Sum.inr i) ∈ (algebraMap R K).range := by
  refine ⟨fun a b hb ↦ ?_, fun b hb ↦ by simpa [Pi.mulSingle_eq_of_ne hb] using hα (Sum.inr i) b,
    by simpa [← Submodule.one_eq_span, Submodule.mem_one] using hα (Sum.inl i) (Sum.inr i)⟩
  by_cases ha : a = Sum.inr i
  · subst ha
    exact Submodule.mem_range_of_mem_span_singleton_algebraMap
      (by simpa [Pi.mulSingle_eq_of_ne hb] using hα (Sum.inr i) b)
  · simpa [Pi.mulSingle_eq_of_ne hb, Pi.mulSingle_eq_of_ne ha,
      ← Submodule.one_eq_span, Submodule.mem_one] using hα a b

omit [Fintype l] in
/-- The entries of {lean}`A` outside the corner, the $`\operatorname{inr}(i)`-th row and the corner
entry of the entrywise shape of $`K(t)` give the lattice condition $`d_b A_{ab} \in R d_a`. -/
private theorem forall_mul_mem_of_apply_mem {t : R} {i : l} {A : Matrix (l ⊕ l) (l ⊕ l) K}
    (hint : ∀ a b, a ≠ Sum.inl i ∨ b ≠ Sum.inr i → A a b ∈ (algebraMap R K).range)
    (hrow : ∀ b, b ≠ Sum.inr i → A (Sum.inr i) b ∈ R ∙ algebraMap R K t)
    (hcorner : algebraMap R K t * A (Sum.inl i) (Sum.inr i) ∈ (algebraMap R K).range) :
    ∀ a b, (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) b * A a b ∈
      R ∙ (Pi.mulSingle (Sum.inr i) (algebraMap R K t) : l ⊕ l → K) a := by
  intro a b
  by_cases hb : b = Sum.inr i
  · subst hb
    by_cases ha : a = Sum.inr i
    · subst ha
      simpa using Submodule.algebraMap_mul_mem_span_singleton_algebraMap
        (hint _ _ (Or.inl Sum.inr_ne_inl))
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne ha, ← Submodule.one_eq_span,
        Submodule.mem_one]
      by_cases ha' : a = Sum.inl i
      · subst ha'
        exact hcorner
      · exact Submodule.mem_range_of_mem_span_singleton_algebraMap
          (Submodule.algebraMap_mul_mem_span_singleton_algebraMap (hint _ _ (Or.inl ha')))
  · rw [Pi.mulSingle_eq_of_ne hb, one_mul]
    by_cases ha : a = Sum.inr i
    · subst ha
      simpa using hrow b hb
    · rw [Pi.mulSingle_eq_of_ne ha, ← Submodule.one_eq_span, Submodule.mem_one]
      exact hint _ _ (Or.inr hb)

/-- *The entrywise description of $`K(t)`*: a similitude {lean}`γ` lies in $`K(t)` exactly when its
multiplier is a unit of {lean}`R`, every entry other than
$`\gamma_{\operatorname{inl}(i), \operatorname{inr}(i)}` lies in {lean}`R`, the
$`\operatorname{inr}(i)`-th row and the $`\operatorname{inl}(i)`-th column lie in $`tR` off the
diagonal, and $`t \gamma_{\operatorname{inl}(i), \operatorname{inr}(i)} \in R`. -/
theorem mem_paramodularLevel_iff_apply_mem {t : R} {i : l} {γ : GSp l K} :
    γ ∈ paramodularLevel K t i ↔
      (∃ u : Rˣ, ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) * J l K *
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ = algebraMap R K u • J l K) ∧
      (∀ a b, a ≠ Sum.inl i ∨ b ≠ Sum.inr i →
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈ (algebraMap R K).range) ∧
      (∀ b, b ≠ Sum.inr i →
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inr i) b ∈ R ∙ algebraMap R K t) ∧
      (∀ a, a ≠ Sum.inl i →
        ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a (Sum.inl i) ∈ R ∙ algebraMap R K t) ∧
      algebraMap R K t * ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inr i) ∈
        (algebraMap R K).range := by
  set A := ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)
  -- The dual lattice condition is the lattice condition for `A' = (A_{swap b, swap a})_{ab}`,
  -- whose `inr i`-th row is the `inl i`-th column of `A`.
  set A' : Matrix (l ⊕ l) (l ⊕ l) K := fun a b ↦ A (Sum.swap b) (Sum.swap a)
  rw [mem_paramodularLevel_iff_weights, forall_swap_mul_mem_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hα, hβ⟩ ↦ ?_, fun ⟨hint, hrow, hcol, hcorner⟩ ↦
    ⟨forall_mul_mem_of_apply_mem hint hrow hcorner, forall_mul_mem_of_apply_mem (A := A')
      (fun a b hab ↦ hint _ _
        (hab.symm.imp (Sum.swap_eq_inl_iff.not.2) (Sum.swap_eq_inr_iff.not.2)))
      (fun b hb ↦ hcol _ (Sum.swap_eq_inl_iff.not.2 hb)) hcorner⟩⟩
  obtain ⟨hint, hrow, hcorner⟩ := apply_mem_of_forall_mul_mem hα
  obtain ⟨hint', hrow', -⟩ := apply_mem_of_forall_mul_mem (A := A') hβ
  refine ⟨fun a b hab ↦ ?_, hrow,
    fun a ha ↦ by simpa [A'] using hrow' _ (Sum.swap_eq_inr_iff.not.2 ha), hcorner⟩
  by_cases hb : b = Sum.inr i
  · subst hb
    simpa [A'] using
      hint' (Sum.inl i) _ (Sum.swap_eq_inr_iff.not.2 (hab.resolve_right (not_not.2 rfl)))
  · exact hint a b hb

/-! ### Comparison with the integral similitudes -/

/-- *$`K(t) \cap \operatorname{GSp}(l \oplus l, R)`*: along an injective {name}`algebraMap`, an
integral similitude lies in $`K(t)` exactly when its $`\operatorname{inr}(i)`-th row and its
$`\operatorname{inl}(i)`-th column are divisible by {lean}`t` off the diagonal. -/
theorem map_mem_paramodularLevel_iff (hinj : Function.Injective (algebraMap R K)) {t : R} {i : l}
    {δ : GSp l R} :
    map l (algebraMap R K) δ ∈ paramodularLevel K t i ↔
      (∀ b, b ≠ Sum.inr i → t ∣ ((δ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inr i) b) ∧
        ∀ a, a ≠ Sum.inl i → t ∣ ((δ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) a (Sum.inl i) := by
  obtain ⟨c, hc⟩ := mem_iff.1 δ.property
  simp only [mem_paramodularLevel_iff_apply_mem, coe_map, Matrix.GeneralLinearGroup.map_apply,
    Submodule.algebraMap_mem_span_singleton_algebraMap_iff hinj, RingHom.mem_range,
    exists_apply_eq_apply, implies_true, true_and, ← map_mul]
  rw [and_true, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨c, map_mul_J_mul_transpose_map_eq_smul (algebraMap R K) hc⟩

/-- *The paramodular group meets $`\operatorname{GSp}(l \oplus l, R)` in the Klingen level*: if
{lean}`t` generates the kernel of {lean}`f : R →+* k` to a field, then
$`K(t) \cap \operatorname{GSp}(l \oplus l, R) = \Pi(f)`. For a prime $`x` this is
$`K(x) \cap \operatorname{GSp}_4(\mathbb{Z}_x) = \Pi(x)`. -/
theorem comap_paramodularLevel_eq_klingenLevel (hinj : Function.Injective (algebraMap R K))
    {k : Type*} [Field k] {f : R →+* k} {t : R} (hf : RingHom.ker f = Ideal.span {t}) (i : l) :
    (paramodularLevel K t i).comap (map l (algebraMap R K)) = klingenLevel l f i := by
  have hdvd (x : R) : t ∣ x ↔ f x = 0 := by
    rw [← RingHom.mem_ker, hf, Ideal.mem_span_singleton]
  ext δ
  rw [Subgroup.mem_comap, map_mem_paramodularLevel_iff hinj, mem_klingenLevel_iff]
  simp only [hdvd]
  -- The row condition follows from the column condition by the symplectic relations.
  refine ⟨And.right, fun h ↦ ⟨fun b hb ↦ ?_, h⟩⟩
  simpa using apply_inr_eq_zero_of_mem_klingenParabolic
    (mem_klingenLevel_iff_map_mem.1 (mem_klingenLevel_iff.2 h)) hb

/-- *At unit level $`K(t)` is the integral similitude group*: for a unit {lean}`t`, along an
injective {name}`algebraMap`, $`K(t) = \operatorname{GSp}(l \oplus l, R)`. -/
theorem paramodularLevel_eq_range_map_of_isUnit (hinj : Function.Injective (algebraMap R K))
    {t : R} (ht : IsUnit t) (i : l) :
    paramodularLevel K t i = (map l (algebraMap R K)).range := by
  refine le_antisymm (fun γ hγ ↦ ?_) ?_
  · -- The entries of an element of `K(t)` lie in `R`, the corner one because `t` is a unit.
    have hint {δ : GSp l K} (hδ : δ ∈ paramodularLevel K t i) (a b : l ⊕ l) :
        ((δ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) a b ∈ (algebraMap R K).range := by
      obtain ⟨-, hint, -, -, hcorner⟩ := mem_paramodularLevel_iff_apply_mem.1 hδ
      by_cases hab : a = Sum.inl i ∧ b = Sum.inr i
      · obtain ⟨rfl, rfl⟩ := hab
        obtain ⟨r, hr⟩ := hcorner
        exact ⟨↑ht.unit⁻¹ * r, by rw [map_mul, hr]; simp [← mul_assoc, ← map_mul]⟩
      · exact hint a b (not_and_or.1 hab)
    obtain ⟨A, hA⟩ := (Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective hinj).2
      ⟨hint hγ, hint (inv_mem hγ)⟩
    have hAmem : A ∈ GSp l R := by
      rw [← map_mem_iff hinj, hA]
      exact γ.property
    exact ⟨⟨A, hAmem⟩, Subtype.ext (by rw [coe_map]; exact hA)⟩
  · rintro _ ⟨δ, rfl⟩
    rw [map_mem_paramodularLevel_iff hinj]
    exact ⟨fun _ _ ↦ ht.dvd, fun _ _ ↦ ht.dvd⟩

/-- The Siegel unipotent element $`\begin{pmatrix} 1 & B \\ 0 & 1 \end{pmatrix}`, with $`B` the
diagonal matrix with single nonzero entry {lean}`s` in place $`(i, i)`, lies in $`K(t)` when
$`t s \in R`. -/
private theorem exists_mem_paramodularLevel_apply_eq {t : R} {i : l} {s : K}
    (hs : algebraMap R K t * s ∈ (algebraMap R K).range) :
    ∃ γ ∈ paramodularLevel K t i,
      ((γ : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inr i) = s := by
  set U := GLSymplectic.upperUnipotent (diagonal (Pi.single i s)) (isSymm_diagonal _)
  refine ⟨⟨U, GLSymplectic_le_GSp l K U.property⟩, ?_, by simp [U]⟩
  rw [mem_paramodularLevel_iff_apply_mem]
  refine ⟨⟨1, by simpa using GLSymplectic.mem_iff.1 U.property⟩, fun a b hab ↦ ?_,
    fun b hb ↦ ?_, fun a ha ↦ ?_, by simpa [U] using hs⟩
  · rcases a with x | x <;> rcases b with y | y <;> rcases eq_or_ne x y with rfl | hxy <;>
      simp_all [U]
  · rcases b with y | y <;> simp_all [U, eq_comm]
  · rcases a with x | x <;> simp_all [U]

/-- *$`K(t)` is integral only at unit level*: along an injective {name}`algebraMap`, if {lean}`t`
becomes a unit in {lean}`K` (for a field {lean}`K`, if $`t \ne 0`), the paramodular group $`K(t)` is
contained in $`\operatorname{GSp}(l \oplus l, R)` exactly when {lean}`t` is a unit of {lean}`R`.
Otherwise the Siegel unipotent element with entry $`t^{-1}` in place
$`(\operatorname{inl}(i), \operatorname{inr}(i))` lies in $`K(t)` but not in
$`\operatorname{GSp}(l \oplus l, R)`. -/
theorem paramodularLevel_le_range_map_iff (hinj : Function.Injective (algebraMap R K)) {t : R}
    (ht : IsUnit (algebraMap R K t)) (i : l) :
    paramodularLevel K t i ≤ (map l (algebraMap R K)).range ↔ IsUnit t := by
  refine ⟨fun h ↦ ?_, fun h ↦ (paramodularLevel_eq_range_map_of_isUnit hinj h i).le⟩
  obtain ⟨γ, hγ, hγs⟩ := exists_mem_paramodularLevel_apply_eq (t := t) (i := i)
    (s := ((ht.unit⁻¹ : Kˣ) : K)) ⟨1, by rw [map_one, IsUnit.mul_val_inv]⟩
  obtain ⟨δ, rfl⟩ := h hγ
  refine .of_mul_eq_one (((δ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
    (Sum.inl i) (Sum.inr i)) (hinj ?_)
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply] at hγs
  simp [hγs]

end GSp

end TauCeti
