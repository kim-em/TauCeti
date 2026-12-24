/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Nondegenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Toral
import Mathlib.Data.Finset.Sort
import TauCeti.Geometry.Symplectic.Darboux.SkewAdjoint
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Williamson's classification of nondegenerate families: the hyperbolic case

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space. A family $`Q` of quadratic
forms on $`V` is nondegenerate ({name}`TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily`) when
the Hamiltonian endomorphisms $`A_{Q i}` generate a Cartan subalgebra $`\mathfrak{h}` of
$`sp(V, \omega)`. Williamson's classification puts such a family, up to its span, into a normal form
made of elliptic, hyperbolic and focus-focus blocks in a suitable Darboux basis. This file proves
the classification for the *split* Cartan subalgebras, those containing an element with $`\dim V`
distinct real eigenvalues:

$`\exists P \in \operatorname{span} Q,\ A_P \text{ has } \dim V \text{ distinct real eigenvalues} \iff \operatorname{span} Q = \operatorname{span}(H_1, \ldots, H_n)`

for the hyperbolic blocks $`H_k = x_k y_k` ({name}`TauCeti.SymplecticForm.hyperbolic`) of some
Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)`
({forward}`TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily.exists_mem_span_card_eq_finrank_iff`).
In particular every form in the span of such a family is a combination $`\sum_k c_k x_k y_k` in
these common coordinates.

The proof has two steps.

* *Normal form of a regular hyperbolic Hamiltonian.* Let $`A_P` have $`\dim V` distinct real
  eigenvalues, with eigenvectors $`e_{\mu}`; they form a basis. Since $`A_P \in sp(V, \omega)`,
  $`(\mu + \nu) \omega(e_{\mu}, e_{\nu}) = 0`, so by nondegeneracy each $`e_{\mu}` pairs
  nontrivially with some $`e_{\nu}` and then $`\nu = -\mu`. Hence the eigenvalues are
  $`\pm a_1, \ldots, \pm a_n` with $`a_k > 0`, and the eigenvectors $`q_k = e_{a_k}` together with
  suitably rescaled $`p_k \propto e_{-a_k}` form a Darboux basis in which $`P = \sum_k a_k x_k y_k`
  ({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_eq_sum_smul_hyperbolic`).
* *Equality of spans.* The forms $`Q_i` Poisson-commute with $`P`, since $`\mathfrak{h}` is abelian,
  and the coefficients $`a_k` are nonzero with distinct squares, so every $`Q_i` is a combination of
  the hyperbolic blocks
  ({name (full := TauCeti.SymplecticForm.IsDarbouxBasis.mem_span_hyperbolic_of_quadraticPoissonBracket_eq_zero)}`IsDarbouxBasis.mem_span_hyperbolic_of_quadraticPoissonBracket_eq_zero`
  in the namespace {name}`TauCeti.SymplecticForm`). The hyperbolic blocks Poisson-commute, and a
  nondegenerate family is maximal among Poisson-commuting families
  ({name}`TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily.span_eq_of_span_le`), so the two
  spans are equal.

Conversely the form $`\sum_k (k + 1) x_k y_k` has the $`2n` distinct eigenvalues $`\pm(k + 1)`.

Equivalently, the split Cartan subalgebras are those all of whose elements have real spectra: a
nondegenerate family whose members $`A_{Q i}` have real spectra (their generalized eigenspaces span
$`V`) spans the hyperbolic blocks of a Darboux basis
({forward (full := TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily.exists_isDarbouxBasis_span_eq_span_hyperbolic_of_iSup_maxGenEigenspace_eq_top)}`exists_isDarbouxBasis_span_eq_span_hyperbolic_of_iSup_maxGenEigenspace_eq_top`
in the namespace {name}`TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily`). Here the members
are semisimple and commute, so the simultaneous hyperbolic normal form
{name}`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_smul_of_skewAdjoint` writes
every $`Q_i` as $`\sum_k c(i, k) H_k` in a common Darboux basis, without choosing a regular element.
This characterizes the split nondegenerate families
({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_span_eq_span_hyperbolic_iff`).

## Main results

All declarations are in the namespace {name}`TauCeti.SymplecticForm`.

* {forward (full := TauCeti.SymplecticForm.exists_isDarbouxBasis_eq_sum_smul_hyperbolic)}`exists_isDarbouxBasis_eq_sum_smul_hyperbolic`:
  a quadratic form whose Hamiltonian endomorphism has $`\dim V` distinct real eigenvalues is
  $`\sum_k a_k x_k y_k` with $`0 < a_1 < \cdots < a_n` in some Darboux basis.
* {forward (full := TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily.exists_isDarbouxBasis_span_eq_span_hyperbolic)}`IsNondegenerateQuadraticFamily.exists_isDarbouxBasis_span_eq_span_hyperbolic`:
  a nondegenerate family whose span contains such a form spans the hyperbolic blocks of a Darboux
  basis.
* {forward (full := TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily.exists_mem_span_card_eq_finrank_iff)}`IsNondegenerateQuadraticFamily.exists_mem_span_card_eq_finrank_iff`:
  this characterizes the nondegenerate families of purely hyperbolic type.
* {forward (full := TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily.exists_isDarbouxBasis_span_eq_span_hyperbolic_of_iSup_maxGenEigenspace_eq_top)}`exists_isDarbouxBasis_span_eq_span_hyperbolic_of_iSup_maxGenEigenspace_eq_top`,
  in the namespace {name}`TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily`: a nondegenerate
  family whose members have real spectra spans the hyperbolic blocks of a Darboux basis.
* {forward (full := TauCeti.SymplecticForm.exists_isDarbouxBasis_span_eq_span_hyperbolic_iff)}`exists_isDarbouxBasis_span_eq_span_hyperbolic_iff`:
  a family spans the hyperbolic blocks of some Darboux basis exactly when it is nondegenerate and
  its members have real spectra.

## References

* J. Williamson, *On the algebraic problem concerning the normal forms of linear dynamical
  systems*, American Journal of Mathematics 58 (1936), 141–163.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Section 1.8.
-/

public section

open Module

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}

/-- The values $`\pm c_k` of an injective positive family {lean}`c` are pairwise distinct. -/
private theorem injective_matrixVecCons_neg {n : ℕ} {c : Fin n → ℝ} (hc : Function.Injective c)
    (hpos : ∀ k, 0 < c k) : Function.Injective fun i : Fin n × Fin 2 ↦ ![c i.1, -c i.1] i.2 := by
  rintro ⟨k, i⟩ ⟨l, j⟩ h
  have hk := hpos k
  have hl := hpos l
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_inj] at h
  · rw [hc h]
  · linarith
  · linarith
  · rw [hc h]

/-- If the Hamiltonian endomorphism $`A_P` has $`\dim V` distinct real eigenvalues $`\mu \in s`,
with eigenvectors {lean}`e μ`, then each {lean}`e μ` pairs nontrivially with the eigenvector
$`e \nu` for $`\nu = -\mu`; in particular $`-\mu \in s`. -/
private theorem exists_neg_apply_ne_zero {P : QuadraticForm ℝ V} {s : Finset ℝ}
    (hs : s.card = finrank ℝ V) {e : s → V}
    (he : ∀ μ : s, (ω.hamiltonianEnd P).HasEigenvector μ (e μ)) (μ : s) :
    ∃ ν : s, (ν : ℝ) = -μ ∧ ω (e μ) (e ν) ≠ 0 := by
  have hA := (LinearMap.mem_skewAdjointSubmodule _).1
    (ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra P)
  -- The eigenvectors form a basis, and `ω (e μ)` vanishes on every `e ν` with `ν ≠ -μ`.
  have hli := (ω.hamiltonianEnd P).eigenvectors_linearIndependent' (fun μ : s ↦ (μ : ℝ))
    Subtype.coe_injective e he
  let E := basisOfLinearIndependentOfCardEqFinrank' e hli (by simpa using hs)
  by_contra! hcon
  have h0 : ω.toBilinForm (e μ) = 0 := E.ext fun ν ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank', LinearMap.zero_apply]
    by_cases hν : (ν : ℝ) = -μ
    · exact hcon ν hν
    · exact hA.apply_eq_zero_of_mem_genEigenspace (isUnit_iff_ne_zero.2 fun h ↦ hν (by linarith))
        (he μ).1 (he ν).1
  exact (he μ).2 (ω.nondegenerate.1 _ fun w ↦ by rw [h0, LinearMap.zero_apply])

/-- A basis $`(q_1, p_1, \ldots, q_n, p_n)` of eigenvectors of $`A_P`, with $`A_P q_k = a_k q_k` and
$`A_P p_k = -a_k p_k` for distinct positive $`a_k` and with $`\omega(q_k, p_k) = 1`, is a Darboux
basis: {lean}`ω` pairs eigenvectors trivially unless their eigenvalues add up to $`0`. -/
private theorem isDarbouxBasis_of_hasEigenvector {P : QuadraticForm ℝ V} {n : ℕ}
    {b : Basis (Fin n × Fin 2) ℝ V} {a : Fin n → ℝ} (ha : Function.Injective a)
    (ha0 : ∀ k, 0 < a k) (hq : ∀ k, (ω.hamiltonianEnd P).HasEigenvector (a k) (b (k, 0)))
    (hp : ∀ k, (ω.hamiltonianEnd P).HasEigenvector (-a k) (b (k, 1)))
    (hqp : ∀ k, ω (b (k, 0)) (b (k, 1)) = 1) : ω.IsDarbouxBasis b := by
  have hA := (LinearMap.mem_skewAdjointSubmodule _).1
    (ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra P)
  have horth {μ ν : ℝ} {u v : V} (hu : (ω.hamiltonianEnd P).HasEigenvector μ u)
      (hv : (ω.hamiltonianEnd P).HasEigenvector ν v) (hμν : μ + ν ≠ 0) : ω u v = 0 :=
    hA.apply_eq_zero_of_mem_genEigenspace hμν.isUnit hu.1 hv.1
  refine ⟨fun k l ↦ horth (hq k) (hq l) (add_pos (ha0 k) (ha0 l)).ne',
    fun k l ↦ horth (hp k) (hp l) (add_neg (neg_neg_of_pos (ha0 k)) (neg_neg_of_pos (ha0 l))).ne,
    fun k l ↦ ?_⟩
  split_ifs with hkl
  · exact hkl ▸ hqp k
  · exact horth (hq k) (hp l) fun h ↦ hkl (ha (by linarith))

/-- A finite set {lean}`s` of reals, stable under negation and not containing $`0`, is enumerated by
the values $`\pm a_k`, where $`a_0 < \cdots < a_{n-1}` are its positive elements. -/
private theorem image_univ_matrixVecCons_neg_orderEmbOfFin {s : Finset ℝ}
    (hneg : ∀ μ ∈ s, -μ ∈ s) (hzero : (0 : ℝ) ∉ s) :
    Finset.univ.image (fun i : Fin (s.filter (0 < ·)).card × Fin 2 ↦
      ![(s.filter (0 < ·)).orderEmbOfFin rfl i.1, -(s.filter (0 < ·)).orderEmbOfFin rfl i.1] i.2) =
      s := by
  set t := s.filter (0 < ·)
  have hrange : Set.range (t.orderEmbOfFin rfl) = t := Finset.range_orderEmbOfFin t rfl
  ext μ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, i⟩, rfl⟩
    have hk := (Finset.mem_filter.1 (t.orderEmbOfFin_mem rfl k)).1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa using hk
    · simpa using hneg _ hk
  · intro hμ
    rcases lt_or_gt_of_ne (show μ ≠ 0 from fun h ↦ hzero (h ▸ hμ)) with hμ0 | hμ0
    · obtain ⟨k, hk⟩ : -μ ∈ Set.range (t.orderEmbOfFin rfl) := by
        rw [hrange, Finset.mem_coe, Finset.mem_filter]
        exact ⟨hneg μ hμ, by linarith⟩
      exact ⟨(k, 1), by simp [hk]⟩
    · obtain ⟨k, hk⟩ : μ ∈ Set.range (t.orderEmbOfFin rfl) := by
        rw [hrange, Finset.mem_coe, Finset.mem_filter]
        exact ⟨hμ, hμ0⟩
      exact ⟨(k, 0), by simp [hk]⟩

variable (ω) in
/-- *A Darboux basis of eigenvectors of a regular hyperbolic Hamiltonian.* If the Hamiltonian
endomorphism $`A_P` of a quadratic form {lean}`P` has $`\dim V` distinct real eigenvalues, listed in
a finite set {lean}`s`, then there are a Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)` and reals
$`0 < a_1 < \cdots < a_n` with $`A_P q_k = a_k q_k` and $`A_P p_k = -a_k p_k`. -/
theorem exists_isDarbouxBasis_hamiltonianEnd_apply_eq {P : QuadraticForm ℝ V} {s : Finset ℝ}
    (hs : s.card = finrank ℝ V) (hP : ∀ μ ∈ s, (ω.hamiltonianEnd P).HasEigenvalue μ) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (a : Fin n → ℝ), ω.IsDarbouxBasis b ∧
      StrictMono a ∧ (∀ k, 0 < a k) ∧ ∀ k, ω.hamiltonianEnd P (b (k, 0)) = a k • b (k, 0) ∧
        ω.hamiltonianEnd P (b (k, 1)) = -a k • b (k, 1) := by
  set A := ω.hamiltonianEnd P
  -- One eigenvector `e μ` for each `μ ∈ s`, paired nontrivially with `e (σ μ)`, `σ μ = -μ`.
  choose e he using fun μ : s ↦ (hP μ μ.property).exists_hasEigenvector
  choose σ hσ hσω using exists_neg_apply_ne_zero hs he
  have hneg (μ : ℝ) (hμ : μ ∈ s) : -μ ∈ s := hσ ⟨μ, hμ⟩ ▸ (σ ⟨μ, hμ⟩).property
  have hzero : (0 : ℝ) ∉ s := fun h0 ↦ by
    have hσ0 : σ ⟨0, h0⟩ = ⟨0, h0⟩ := Subtype.ext (by simp [hσ])
    exact hσω ⟨0, h0⟩ (by rw [hσ0, ω.self_eq_zero])
  -- The positive eigenvalues `0 < a₀ < ⋯ < aₙ₋₁`; the eigenvalues are the `±aₖ`.
  set t := s.filter (0 < ·)
  set n := t.card
  let a : Fin n → ℝ := fun k ↦ t.orderEmbOfFin rfl k
  have ha : StrictMono a := (t.orderEmbOfFin rfl).strictMono
  have hat (k : Fin n) : a k ∈ s ∧ 0 < a k := Finset.mem_filter.1 (t.orderEmbOfFin_mem rfl k)
  -- The Darboux basis `qₖ = e aₖ`, `pₖ = ω(qₖ, e (-aₖ))⁻¹ • e (-aₖ)`.
  let μ (k : Fin n) : s := ⟨a k, (hat k).1⟩
  let c (k : Fin n) : ℝ := (ω (e (μ k)) (e (σ (μ k))))⁻¹
  let f : Fin n × Fin 2 → V := fun i ↦ ![e (μ i.1), c i.1 • e (σ (μ i.1))] i.2
  let ev : Fin n × Fin 2 → ℝ := fun i ↦ ![a i.1, -a i.1] i.2
  have hf (k : Fin n) (i : Fin 2) : A.HasEigenvector (ev (k, i)) (f (k, i)) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact he (μ k)
    · refine ⟨Module.End.mem_eigenspace_iff.2 ?_, smul_ne_zero (inv_ne_zero (hσω _)) (he _).2⟩
      simp [f, ev, μ, (he _).apply_eq_smul, hσ, smul_comm (c k)]
  have hev : Function.Injective ev := injective_matrixVecCons_neg ha.injective fun k ↦ (hat k).2
  have hcard : Fintype.card (Fin n × Fin 2) = finrank ℝ V := by
    rw [← hs, ← image_univ_matrixVecCons_neg_orderEmbOfFin hneg hzero,
      Finset.card_image_of_injective _ hev, Finset.card_univ]
  let b := basisOfLinearIndependentOfCardEqFinrank' f
    (A.eigenvectors_linearIndependent' ev hev f fun ⟨k, i⟩ ↦ hf k i) hcard
  have hbf' : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hbf (k : Fin n) (i : Fin 2) : A.HasEigenvector (ev (k, i)) (b (k, i)) := by
    rw [hbf']
    exact hf k i
  have hb : ω.IsDarbouxBasis b :=
    isDarbouxBasis_of_hasEigenvector ha.injective (fun k ↦ (hat k).2) (fun k ↦ hbf k 0)
      (fun k ↦ hbf k 1) fun k ↦ by
        simp only [hbf', f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          map_smul, smul_eq_mul, c]
        exact inv_mul_cancel₀ (hσω _)
  exact ⟨n, b, a, hb, ha, fun k ↦ (hat k).2, fun k ↦
    ⟨(hbf k 0).apply_eq_smul, (hbf k 1).apply_eq_smul⟩⟩

variable (ω) in
/-- *Williamson's normal form of a regular hyperbolic quadratic Hamiltonian.* If the Hamiltonian
endomorphism $`A_P` of a quadratic form {lean}`P` has $`\dim V` distinct real eigenvalues, listed in
a finite set {lean}`s`, then there are a Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)` and reals
$`0 < a_1 < \cdots < a_n` with $`P = \sum_k a_k x_k y_k`. -/
theorem exists_isDarbouxBasis_eq_sum_smul_hyperbolic {P : QuadraticForm ℝ V} {s : Finset ℝ}
    (hs : s.card = finrank ℝ V) (hP : ∀ μ ∈ s, (ω.hamiltonianEnd P).HasEigenvalue μ) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (a : Fin n → ℝ), ω.IsDarbouxBasis b ∧
      StrictMono a ∧ (∀ k, 0 < a k) ∧ P = ∑ k, a k • hyperbolic b k := by
  obtain ⟨n, b, a, hb, ha, ha0, hA⟩ := ω.exists_isDarbouxBasis_hamiltonianEnd_apply_eq hs hP
  refine ⟨n, b, a, hb, ha, ha0, ?_⟩
  rw [hb.eq_sum_smul_ellipticHyperbolic_of_hamiltonianEnd_apply ∅ (R := P) (c := a)
    (by simpa using hA), ellipticHyperbolic_empty]

namespace IsNondegenerateQuadraticFamily

variable {ι : Type*} {Q : ι → QuadraticForm ℝ V}

/-- *Williamson's classification, hyperbolic case.* If the span of a nondegenerate family {lean}`Q`
of quadratic forms contains a form whose Hamiltonian endomorphism has $`\dim V` distinct real
eigenvalues, then there is a Darboux basis whose hyperbolic blocks $`H_k = x_k y_k` span the same
space as {lean}`Q`. -/
theorem exists_isDarbouxBasis_span_eq_span_hyperbolic (h : ω.IsNondegenerateQuadraticFamily Q)
    {P : QuadraticForm ℝ V} (hP : P ∈ Submodule.span ℝ (Set.range Q)) {s : Finset ℝ}
    (hs : s.card = finrank ℝ V) (hPs : ∀ μ ∈ s, (ω.hamiltonianEnd P).HasEigenvalue μ) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b ∧
      Submodule.span ℝ (Set.range Q) = Submodule.span ℝ (Set.range (hyperbolic b)) := by
  obtain ⟨n, b, a, hb, ha, ha0, rfl⟩ := ω.exists_isDarbouxBasis_eq_sum_smul_hyperbolic hs hPs
  refine ⟨n, b, hb, h.span_eq_of_span_le hb.quadraticPoissonBracket_hyperbolic
    (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨i, rfl⟩
  -- `Q i` Poisson-commutes with the regular element `∑ₖ aₖ Hₖ`, so it is a combination of the
  -- `Hₖ`.
  exact hb.mem_span_hyperbolic_of_quadraticPoissonBracket_eq_zero
    (fun k l hkl hsq ↦
      hkl (ha.injective ((pow_left_inj₀ (ha0 k).le (ha0 l).le two_ne_zero).1 hsq)))
    (fun k ↦ (ha0 k).ne')
    (ω.quadraticPoissonBracket_eq_zero_of_mem_span h.quadraticPoissonBracket_eq_zero
      (Submodule.subset_span ⟨i, rfl⟩) hP)

/-- *Nondegenerate families of hyperbolic type.* The span of a nondegenerate family {lean}`Q` of
quadratic forms contains a form whose Hamiltonian endomorphism has $`\dim V` distinct real
eigenvalues exactly when it is the span of the hyperbolic blocks $`H_k = x_k y_k` of some Darboux
basis. -/
theorem exists_mem_span_card_eq_finrank_iff (h : ω.IsNondegenerateQuadraticFamily Q) :
    (∃ P ∈ Submodule.span ℝ (Set.range Q), ∃ s : Finset ℝ, s.card = finrank ℝ V ∧
        ∀ μ ∈ s, (ω.hamiltonianEnd P).HasEigenvalue μ) ↔
      ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b ∧
        Submodule.span ℝ (Set.range Q) = Submodule.span ℝ (Set.range (hyperbolic b)) := by
  refine ⟨fun ⟨P, hP, s, hs, hPs⟩ ↦ h.exists_isDarbouxBasis_span_eq_span_hyperbolic hP hs hPs,
    fun ⟨n, b, hb, hspan⟩ ↦ ?_⟩
  -- The form `∑ₖ (k + 1) Hₖ` has the eigenvalues `±(k + 1)`, with eigenvectors `qₖ` and `pₖ`.
  let c : Fin n → ℝ := fun k ↦ k + 1
  let ev : Fin n × Fin 2 → ℝ := fun i ↦ ![c i.1, -c i.1] i.2
  have hc (k : Fin n) : 0 < c k := by positivity
  have hev : Function.Injective ev :=
    injective_matrixVecCons_neg (fun k l h ↦ Fin.ext (by simpa [c] using h)) hc
  refine ⟨∑ k, c k • hyperbolic b k, ?_, Finset.univ.image ev, ?_, ?_⟩
  · rw [hspan]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Finset.card_image_of_injective _ hev, Finset.card_univ, ← finrank_eq_card_basis b]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ ⟨k, i⟩ rfl
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := b (k, i))
      ⟨Module.End.mem_eigenspace_iff.2 ?_, b.ne_zero _⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [hb.hamiltonianEnd_sum_smul_hyperbolic_apply_fst]
      simp [ev]
    · rw [hb.hamiltonianEnd_sum_smul_hyperbolic_apply_snd]
      simp [ev]

/-- *Williamson's theorem for split Cartan subalgebras.* A nondegenerate family of quadratic forms
whose Hamiltonian endomorphisms have real spectra (their generalized eigenspaces span {lean}`V`)
spans the same space of quadratic forms as the hyperbolic blocks $`H_k = x_k y_k` of some Darboux
basis. -/
theorem exists_isDarbouxBasis_span_eq_span_hyperbolic_of_iSup_maxGenEigenspace_eq_top
    (h : ω.IsNondegenerateQuadraticFamily Q)
    (hsplit : ∀ i, ⨆ μ, (ω.hamiltonianEnd (Q i)).maxGenEigenspace μ = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b ∧
      Submodule.span ℝ (Set.range Q) = Submodule.span ℝ (Set.range (hyperbolic b)) := by
  obtain ⟨n, b, c, hb, hc⟩ := exists_isDarbouxBasis_forall_apply_eq_smul_of_skewAdjoint
    (fun i ↦ ω.hamiltonianEnd (Q i)) (fun i ↦ ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra _)
    (fun i j _ ↦ (quadraticPoissonBracket_eq_zero_iff (ω := ω)).1
      (h.quadraticPoissonBracket_eq_zero i j))
    (fun i ↦ h.isSemisimple_hamiltonianEnd (Submodule.subset_span ⟨i, rfl⟩)) hsplit
  refine ⟨n, b, hb, h.span_eq_of_span_le hb.quadraticPoissonBracket_hyperbolic
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))⟩
  -- Each `Q i` is the combination `∑ₖ c i k Hₖ` of the hyperbolic blocks.
  rw [hb.eq_sum_smul_ellipticHyperbolic_of_hamiltonianEnd_apply ∅ (R := Q i) (c := c i)
    (by simpa using hc i), ellipticHyperbolic_empty]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

end IsNondegenerateQuadraticFamily

variable {ι : Type*} {Q : ι → QuadraticForm ℝ V}

/-- *Classification of split nondegenerate families.* A family of quadratic forms spans the same
space as the hyperbolic blocks $`H_k = x_k y_k` of some Darboux basis exactly when it is
nondegenerate and the Hamiltonian endomorphisms of its members have real spectra. -/
theorem exists_isDarbouxBasis_span_eq_span_hyperbolic_iff :
    (∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b ∧
      Submodule.span ℝ (Set.range Q) = Submodule.span ℝ (Set.range (hyperbolic b))) ↔
      ω.IsNondegenerateQuadraticFamily Q ∧
        ∀ i, ⨆ μ, (ω.hamiltonianEnd (Q i)).maxGenEigenspace μ = ⊤ := by
  refine ⟨?_, fun ⟨h, hsplit⟩ ↦
    h.exists_isDarbouxBasis_span_eq_span_hyperbolic_of_iSup_maxGenEigenspace_eq_top hsplit⟩
  rintro ⟨n, b, hb, hspan⟩
  refine ⟨(isNondegenerateQuadraticFamily_iff_of_span_eq hspan).2
    hb.isNondegenerateQuadraticFamily_hyperbolic, fun i ↦ ?_⟩
  -- Each `Q i` is a combination `∑ₖ cₖ Hₖ` of the hyperbolic blocks, hence diagonal in `b`.
  have hQ : Q i ∈ Submodule.span ℝ (Set.range (hyperbolic b)) := by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hQ
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨⟨k, a⟩, rfl⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · refine Submodule.mem_iSup_of_mem (c k) (Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 ?_))
    rw [← hc, hb.hamiltonianEnd_sum_smul_hyperbolic_apply_fst]
  · refine Submodule.mem_iSup_of_mem (-c k) (Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 ?_))
    rw [← hc, hb.hamiltonianEnd_sum_smul_hyperbolic_apply_snd]

end TauCeti.SymplecticForm
