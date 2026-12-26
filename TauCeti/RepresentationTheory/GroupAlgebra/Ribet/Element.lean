/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Family
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Ideal
import TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# Ribet's element for a matrix of tied rows

Let $`O` be a commutative ring, $`L` a commutative $`O`-algebra, $`G` a monoid and $`u(x)`, an
$`O`-algebra map from $`O[G]` to $`\operatorname{Matrix}(\sigma, \sigma, O)`, ($`x \in Y`) a family
of representations. Let $`S` be an $`O`-subalgebra of the functions $`Y \to L` containing, as
functions of $`x`, the coefficients of the characteristic polynomials of the $`u(x, g)` for
$`g \in G`, and let $`\mathcal{J}` be an $`S`-submodule of the functions $`Y \to L`. A row of
elements of $`O[G]` is _tied_ to $`y \in O[G]^N` modulo $`\rho_0 \in O[G]` when its product with
$`y` lies in $`\mathfrak{a} + I \rho_0`, where $`I` is the left ideal spanned by the entries of $`y`
and $`\mathfrak{a}` is the left ideal spanned by the $`w` such that
$`x \mapsto \operatorname{tr}(u(x, w g))` lies in $`\mathcal{J}` for every $`g \in G`.

{forward}`TauCeti.exists_ribet_element_of_tied_rows` shows that for a square matrix $`B` of tied
rows and every $`\rho_1 \in O[G]`, a single $`f \in S` multiplies the functions
$`x \mapsto \det u x w` ($`w \in I`) into $`\mathcal{J}`, and takes the value
$`\det(u(x, B)) \cdot tr(u, x, \rho_1)` at every $`x` with $`u(x, \rho_1 \rho_0) = 0`; here
$`\det(u(x, B))` is the determinant of the block matrix $`(u x (B i j))_{i,j}`.

{forward}`TauCeti.exists_ribet_element_of_tied_rows_of_blocks` is the form used in Ribet's method:
on a set $`\mathcal{X} \subseteq Y` where every $`u(x)` is the block sum of a representation
$`\psi x` and of characters $`\eta t`, with $`\rho_1` killed by $`\psi x` and by every $`\eta t` but
$`\eta t_0`, on which it is $`\mu_0`, and $`\eta t_0 \rho_0 = 0`, the element $`f` takes at
$`x \in \mathcal{X}` the value $`\mu_0 \cdot \det(\psi(x, B)) \cdot \prod_t \det(\eta(t, B))`.
{forward}`TauCeti.exists_ribet_element_sum_of_tied_rows_of_blocks` glues these elements: given
$`k \in O[G]` acting as $`0` on the blocks and as $`1` on the characters, square matrices $`B_0` and
$`M(m)` of tied rows and weights $`c(m)`, one $`f` takes at $`x \in \mathcal{X}` the value
$`\sum_m c(m) \cdot (\mu_0 \cdot \det(\psi(x, B_0)) \cdot \prod_t \det(\eta(t, M(m))))`, reading the
block on $`B_0` and the characters on the $`M(m)`.

## Ribet's lemma to first order: the gluing

Over $`R_J = O[X_j : j \in J]`, let $`u(x, g)` ($`x \in Y`, $`g \in G`) be matrices over $`O` with
coordinates $`z(g)` in the $`u(x, \operatorname{gen}(i)) - 1`, extended to algebra maps
$`U x : R_J[G] \to M_{\sigma}(R_J)`, and let $`S`, $`\mathcal{J}` be an algebra and a module of
families $`Y \to L[X_j]` such that $`\mathcal{J}` is a trace ideal ({name}`TauCeti.IsTraceIdeal`)
for the $`u(x, g)` read over $`L`.

* {forward}`TauCeti.exists_sum_mul_eq_add_mul_of_mem_tiedRows`: the tied rows
  ({name}`TauCeti.MonoidAlgebra.tiedRows`) satisfy the row hypothesis of Ribet's element. This
  combines {name}`TauCeti.IsTraceIdeal.tieIdeal_le` (in
  {module}`TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal`): every element of the tie ideal
  ({name}`TauCeti.tieIdeal`) of the $`U(x)` for $`\rho_0` is an element of the left ideal spanned by
  the $`w` whose trace families $`x \mapsto \operatorname{tr}(U(x, w g))` lie in $`\mathcal{J}`,
  plus $`r \rho_0` for some $`r` in the augmentation ideal, with
  {name}`TauCeti.exists_mem_span_forall_map_eq_sub_augmentation` (in
  {module}`TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates`): every $`v \in R_J[G]` acts
  under the $`U(x)` as an element of the left ideal spanned by the $`\operatorname{gen}(i) - 1`,
  plus its augmentation.
* {forward}`TauCeti.exists_ribet_element_sum_of_isTraceIdeal`: suppose that on a finite
  $`\mathcal{X} \subseteq Y` every $`U(x)` is the block sum of $`\psi x` and of characters $`\eta t`
  with $`\eta t_0` trivial, and that some $`\gamma x` acts on $`\psi x` by a scalar $`y x \in O`
  with $`y(x) - 1` a unit and trivially on the characters. Let $`q_0 \in R_J[G]` act as $`\mu_0` on
  $`\eta t_0` and as $`0` on the other characters, let $`B_0` and $`M(m)` be square matrices of rows
  tied for the tie ideal of the tied normalizer ({name}`TauCeti.tiedNormalizer`) of
  $`(\gamma', a', c_1)`, and let $`c m \in R_J`. Then some $`f \in S` multiplies every family
  $`x \mapsto \det(\sum_g \theta_g (u(x, g) - 1))`, $`\theta` a finitely supported function from
  $`G` to $`O`, read over $`L`, into $`\mathcal{J}`, and takes at $`x \in \mathcal{X}` the value
  $`\sum_m c(m) \cdot (\mu_0 \cdot \det(\psi(x, B_0)) \cdot \prod_t \det(\eta(t, M(m))))`, read over
  $`L`.

## Implementation notes

The family $`u` is one representation $`\rho` of $`S[G]` over the ring of functions $`Y \to L`,
built from {name}`TauCeti.familyMatrixRep`, whose characteristic polynomials have coefficients in
$`S` by Amitsur's theorem ({name}`TauCeti.charpoly_coeff_lift_mem`), since they do on the elements
of $`G`. Ribet's polynomial ({name}`AlgHom.exists_ribet_polynomial`) for $`\rho`, with the two-sided
ideal {name}`TauCeti.traceIdeal` of $`\rho` and $`\mathcal{J}`, of the elements whose traces
against $`S[G]` lie in $`\mathcal{J}`, gives $`P \in S[X]`, and $`f` is the trace
of $`\rho (\rho_1 P(\rho_0))`.

The element of $`R_J[G]` acting as $`0` on the blocks and as $`1` on the characters is the product,
over $`x \in \mathcal{X}`, of the $`(y x - 1)^{-1} (y x - \gamma x)`
({name}`TauCeti.exists_forall_map_eq_zero_and_forall_map_eq_one`). To apply Ribet's element over the
base $`R_J`, the algebra $`S` and the module $`\mathcal{J}` are viewed over $`R_J`, which acts on
$`L[X_j]` through {name}`MvPolynomial.map` ({name}`MvPolynomial.algebraMvPolynomial`), with
{name}`TauCeti.IsTraceIdeal.exists_mvPolynomial_subalgebra_submodule`.

## References

* K. A. Ribet, _A modular construction of unramified p-extensions of $`\mathbb{Q}(\mu_p)`_, Invent.
  Math. *34* (1976), 151–162.
* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque *324* (2009), Chapter 1.

## Provenance

The statement and the route through a representation of $`S[G]` follow the source's Ribet element
theorem for tied rows (file [src/New/Congruences/FirstOrder/RibetMethod.lean][RibetMethod]) in
grh-lean (https://github.com/lsernau/grh-lean, at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). The gluing follows the source's lemma writing a trace-ideal multiplier as a sum of
determinants and the source's lemma on the products of tied rows (file
[src/New/Congruences/FirstOrder/RibetLemma.lean][RibetLemma]); its steps on the generators, the
characters and the tie ideal are in
{module}`TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates` and
{module}`TauCeti.RepresentationTheory.GroupAlgebra.TraceIdeal`. Here the representations enter
through algebra maps $`U(x)` on $`R_J[G]` characterized on $`G`, the gluing over a general base
({forward}`TauCeti.exists_ribet_element_sum_of_tied_rows_of_blocks`) is separated from the reading
over $`R_J`, and the coordinates of $`u(x, g) - 1` are used directly instead of rows over $`R_J[G]`.

[RibetMethod]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetMethod.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RibetLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetLemma.lean
-/

public section

open Matrix Polynomial MonoidAlgebra

namespace TauCeti

variable {O L Y G σ N : Type*} [CommRing O] [CommRing L] [Algebra O L] [Monoid G]
  [Fintype σ] [DecidableEq σ] [Fintype N] [DecidableEq N]

/-- The family {lean}`u` as one representation of $`O[G]` over the ring of functions $`Y \to L`. -/
private noncomputable def familyAlgHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O) :
    MonoidAlgebra O G →ₐ[O] Matrix σ σ (Y → L) :=
  lift O _ G (familyMatrixRep fun x ↦ (u x : MonoidAlgebra O G →* Matrix σ σ O).comp (of O G))

@[simp]
private theorem familyAlgHom_apply (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) (i j : σ) (x : Y) :
    familyAlgHom (L := L) u r i j x = algebraMap O L (u x r i j) := by
  rw [familyAlgHom, lift_familyMatrixRep_apply, ← lift_unique']

private theorem trace_familyAlgHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) :
    (familyAlgHom (L := L) u r).trace = fun x ↦ algebraMap O L (u x r).trace := by
  simp only [familyAlgHom, trace_lift_familyMatrixRep, ← lift_unique']

private theorem det_familyAlgHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) :
    (familyAlgHom (L := L) u r).det = fun x ↦ algebraMap O L (u x r).det := by
  simp only [familyAlgHom, det_lift_familyMatrixRep, ← lift_unique']

private theorem charpoly_familyAlgHom_coeff (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (r : MonoidAlgebra O G) (k : ℕ) :
    (familyAlgHom (L := L) u r).charpoly.coeff k =
      fun x ↦ algebraMap O L ((u x r).charpoly.coeff k) := by
  simp only [familyAlgHom, charpoly_coeff_lift_familyMatrixRep, ← lift_unique']

/-- The family {lean}`u` as one representation of $`S[G]` over the ring of functions $`Y \to L`. -/
private noncomputable def familyLift (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) : MonoidAlgebra S G →ₐ[S] Matrix σ σ (Y → L) :=
  MonoidAlgebra.lift S (Matrix σ σ (Y → L)) G
    ((familyAlgHom (L := L) u : MonoidAlgebra O G →* Matrix σ σ (Y → L)).comp (of O G))

private theorem familyLift_mapRingHom (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (r : MonoidAlgebra O G) :
    familyLift u S (mapRingHom G (algebraMap O S) r) = familyAlgHom u r := by
  have : ((familyLift u S).restrictScalars O).comp (mapAlgHom G (Algebra.ofId O S)) =
      familyAlgHom u :=
    algHom_ext (fun g ↦ by simp [familyLift]) (Subsingleton.elim _ _)
  exact congr($this r)

/-- The characteristic polynomials of {lean}`familyLift u S` have coefficients in {lean}`S`, by
Amitsur's theorem, since those of the elements of {lean}`G` do. -/
private theorem familyLift_charpoly_coeff_mem (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (a : MonoidAlgebra S G) (k : ℕ) :
    (familyLift u S a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range := by
  rw [familyLift, RingHom.mem_range, ← Set.mem_range, ← Algebra.mem_bot]
  refine charpoly_coeff_lift_mem (fun g k ↦ Algebra.mem_bot.2 (Set.mem_range.2 ?_)) a k
  exact ⟨⟨_, hS g k⟩, by simp [charpoly_familyAlgHom_coeff]⟩

/-- The left ideal spanned by the $`w` whose traces $`x \mapsto \operatorname{tr}(u(x, w g))` lie in
{lean}`𝒥` maps into the trace ideal of {lean}`𝒥` along {lean}`familyLift u S`. -/
private theorem mapRingHom_mem_traceIdeal (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (𝒥 : Submodule S (Y → L)) {a : MonoidAlgebra O G}
    (ha : a ∈ Submodule.span (MonoidAlgebra O G)
      {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥}) :
    mapRingHom G (algebraMap O S) a ∈ traceIdeal (familyLift u S) 𝒥.toAddSubgroup := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a a' _ _ ha ha' => simpa using TwoSidedIdeal.add_mem _ ha ha'
  | smul c a _ ha => simpa using TwoSidedIdeal.mul_mem_left _ _ _ ha
  | mem w hw =>
    refine mem_traceIdeal.2 fun s ↦ ?_
    induction s using MonoidAlgebra.induction_on with
    | of g =>
      have : of S G g = mapRingHom G (algebraMap O S) (single g 1) := by simp
      rw [this, ← map_mul, familyLift_mapRingHom, trace_familyAlgHom]
      exact hw g
    | add s s' hs hs' => simpa [mul_add] using add_mem hs hs'
    | smul c s hs => simpa using 𝒥.smul_mem c hs

/-- Where $`\rho_1 \rho_0` acts as $`0`, $`\rho_1 P(\rho_0)` acts with the trace of $`P(0) \rho_1`.
-/
private theorem trace_familyLift_mul_aeval_apply (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (ρ₀ ρ₁ : MonoidAlgebra O G) (P : (↥S)[X]) {x : Y}
    (hx : u x (ρ₁ * ρ₀) = 0) :
    (familyLift u S (mapRingHom G (algebraMap O S) ρ₁ *
        aeval (mapRingHom G (algebraMap O S) ρ₀) P)).trace x =
      (P.coeff 0 : Y → L) x * algebraMap O L (u x ρ₁).trace := by
  set ι := mapRingHom G (algebraMap O S)
  have hsplit : ι ρ₁ * aeval (ι ρ₀) P = ι (ρ₁ * ρ₀) * aeval (ι ρ₀) P.divX + P.coeff 0 • ι ρ₁ := by
    conv_lhs => rw [← P.X_mul_divX_add]
    simp only [map_add, map_mul, aeval_X, aeval_C, mul_add, mul_assoc, Algebra.smul_def]
    rw [Algebra.commutes]
  have h0 : (familyAlgHom u (ρ₁ * ρ₀) * familyLift u S (aeval (ι ρ₀) P.divX)).trace x = 0 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply,
      familyAlgHom_apply, hx, Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  rw [hsplit, map_add, map_mul, map_smul, familyLift_mapRingHom, familyLift_mapRingHom]
  simp [-map_mul, h0, trace_familyAlgHom, Subalgebra.smul_def]

/-- At a point {lean}`x`, the determinant of the block matrix of {lean}`B` along
{lean}`familyLift u S` is that of the block matrix of {lean}`B` along {lean}`u x`. -/
private theorem det_comp_map_familyLift_apply (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L)) (B : Matrix N N (MonoidAlgebra O G)) (x : Y) :
    (comp N N σ σ (Y → L) ((B.map (mapRingHom G (algebraMap O S))).map (familyLift u S))).det x =
      algebraMap O L (comp N N σ σ O (B.map (u x))).det := by
  have h := RingHom.map_det (Pi.evalRingHom (fun _ : Y ↦ L) x)
    (comp N N σ σ (Y → L) ((B.map (mapRingHom G (algebraMap O S))).map (familyLift u S)))
  rw [Pi.evalRingHom_apply] at h
  rw [h, RingHom.map_det]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [familyLift_mapRingHom]

/-- *Ribet's element for a matrix of tied rows.* Let $`u(x)`, an $`O`-algebra map from $`O[G]` to
$`\operatorname{Matrix}(\sigma, \sigma, O)`, ($`x \in Y`) be representations and {lean}`S` an
{lean}`O`-subalgebra of the functions $`Y \to L` containing the functions $`x \mapsto` coefficients
of the characteristic polynomial of $`u(x, g)`, for $`g \in G`. Let {lean}`𝒥` be an
{lean}`S`-submodule of the functions $`Y \to L`, $`I` the left ideal spanned by $`y : N \to O[G]`,
$`\mathfrak{a}` the left ideal spanned by the $`w` such that
$`x \mapsto \operatorname{tr}(u(x, w g))` lies in {lean}`𝒥` for every $`g \in G`, and {lean}`B` a
square matrix with $`(B y)_i \in \mathfrak{a} + I \rho_0` for every $`i`. Then for every {lean}`ρ₁`
some $`f \in S` has $`f \cdot (x \mapsto \det(u(x, w))) \in \mathcal{J}` for every $`w \in I`, and
at every $`x` with $`u(x, \rho_1 \cdot \rho_0) = 0`, $`f(x)` is the determinant of the block matrix
$`(u x (B i j))_{i,j}` times the trace of $`u x \rho_1`. -/
theorem exists_ribet_element_of_tied_rows (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → MonoidAlgebra O G) (ρ₀ ρ₁ : MonoidAlgebra O G)
    (B : Matrix N N (MonoidAlgebra O G))
    (hB : ∀ i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (B *ᵥ y) i = a + z * ρ₀) :
    ∃ f ∈ S, (∀ w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        f * (fun x ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x, u x (ρ₁ * ρ₀) = 0 →
        f x = algebraMap O L ((comp N N σ σ O (B.map (u x))).det * (u x ρ₁).trace) := by
  let ρ := familyLift u S
  let ι := mapRingHom G (algebraMap O S)
  have hchar := familyLift_charpoly_coeff_mem u S hS
  let 𝔞 : TwoSidedIdeal (MonoidAlgebra S G) := traceIdeal ρ 𝒥.toAddSubgroup
  -- `ι` maps the left ideal spanned by `y` into the left ideal spanned by `ι ∘ y`.
  have hspan {w : MonoidAlgebra O G} (hw : w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y)) :
      ι w ∈ Submodule.span (MonoidAlgebra S G) (Set.range (ι ∘ y)) := by
    have h := Ideal.mem_map_of_mem ι (I := Ideal.span (Set.range y)) hw
    rwa [Ideal.map_span, ← Set.range_comp] at h
  have hrows (i : N) : ∃ a ∈ 𝔞, ∃ z ∈ Submodule.span (MonoidAlgebra S G) (Set.range (ι ∘ y)),
      (B.map ι *ᵥ ι ∘ y) i = a + z * ι ρ₀ := by
    obtain ⟨a, ha, z, hz, h⟩ := hB i
    refine ⟨ι a, mapRingHom_mem_traceIdeal u S 𝒥 ha, ι z, hspan hz, ?_⟩
    rw [← RingHom.map_mulVec, h, map_add, map_mul]
  have htop : Submodule.span S {w : MonoidAlgebra S G |
      ∀ k, (ρ w).charpoly.coeff k ∈ (algebraMap S (Y → L)).range} = ⊤ :=
    eq_top_iff.2 fun w _ ↦ Submodule.subset_span (hchar w)
  -- Elaborating the polynomial of Ribet's method in one step is slow, so `hP` is stated first.
  have hP := AlgHom.exists_ribet_polynomial (R := S) (L := Y → L) (Λ := MonoidAlgebra S G)
    (N := N) ρ
  obtain ⟨P, hP0, -, htr, hδ⟩ := hP htop 𝔞 (fun _ ↦ mem_traceIdeal_of_map_eq_zero _) (ι ∘ y)
    (ι ρ₀) (B.map ι) hrows
  -- `f` is the trace of `ρ (ρ₁ P(ρ₀))`.
  obtain ⟨c, hc⟩ := htr (ι ρ₁)
  rw [Subalgebra.algebraMap_apply] at hc hP0
  refine ⟨c, c.property, fun w hw ↦ ?_, fun x hx ↦ ?_⟩
  · -- `det (u x w)` is the scalar `D` of `S` with `ρ (v * ι w) = D` for some `v`.
    obtain ⟨v, D, hD, hv, -⟩ :=
      AlgHom.exists_mul_eq_smul_one_of_charpoly_coeff_mem_range ρ (hchar (ι w))
    obtain ⟨a, ha, hDa⟩ := hδ (ι ρ₁) D ⟨v * ι w, Submodule.smul_mem _ v (hspan hw),
      by rw [map_mul, hv, Algebra.algebraMap_eq_smul_one]⟩
    have hdet : (fun x ↦ algebraMap O L (u x w).det) = algebraMap S (Y → L) D := by
      rw [← hD, familyLift_mapRingHom, det_familyAlgHom]
    rw [hdet, mul_comm, hc, hDa]
    exact trace_mem_of_mem_traceIdeal ha
  · rw [hc, trace_familyLift_mul_aeval_apply u S ρ₀ ρ₁ P hx, coeff_zero_eq_eval_zero, hP0,
      det_comp_map_familyLift_apply, map_mul]

/-- *Ribet's element for a matrix of tied rows, on block points.* In the setting of
{name}`TauCeti.exists_ribet_element_of_tied_rows`, suppose that on a set $`\mathcal{X} \subseteq Y`
every $`u(x)` is, after reindexing along $`e : r \oplus T \simeq \sigma`, the block sum of a
representation $`\psi x` and of characters $`\eta t`, that $`\psi x \rho_1 = 0`, that
$`\eta t \rho_1` is {lean}`μ₀` for $`t = t_0` and $`0` otherwise, and that {lean}`η t₀ ρ₀ = 0`. Then
some $`f \in S` has $`f \cdot (x \mapsto \det(u(x, w))) \in \mathcal{J}` for every $`w` in the left
ideal spanned by {lean}`y`, and
$`f(x) = \mu_0 \cdot \det(\psi(x, B)) \cdot \prod_t \det(\eta(t, B))` for every
$`x \in \mathcal{X}`, where $`\det(\psi(x, B))` is the determinant of the block matrix
$`(\psi x (B i j))_{i,j}`. -/
theorem exists_ribet_element_of_tied_rows_of_blocks {r T : Type*} [Fintype r] [DecidableEq r]
    [Fintype T] [DecidableEq T] {e : r ⊕ T ≃ σ} (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O)
    (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → MonoidAlgebra O G) (ρ₀ ρ₁ : MonoidAlgebra O G)
    (B : Matrix N N (MonoidAlgebra O G))
    (hB : ∀ i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → MonoidAlgebra O G →ₐ[O] Matrix r r O)
    (η : T → MonoidAlgebra O G →ₐ[O] O)
    (hu : ∀ (x : 𝓧) (w : MonoidAlgebra O G),
      u x w = reindex e e (fromBlocks (ψ x w) 0 0 (diagonal fun t ↦ η t w)))
    (hψ : ∀ x : 𝓧, ψ x ρ₁ = 0) (t₀ : T) {μ₀ : O} (hη₁ : ∀ t, η t ρ₁ = if t = t₀ then μ₀ else 0)
    (hη₀ : η t₀ ρ₀ = 0) :
    ∃ f ∈ S, (∀ w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        f * (fun x ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, f x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ t, (B.map (η t)).det) := by
  obtain ⟨f, hf, hJ, hval⟩ := exists_ribet_element_of_tied_rows u S hS 𝒥 y ρ₀ ρ₁ B hB
  refine ⟨f, hf, hJ, fun x ↦ ?_⟩
  have hη (t : T) : η t (ρ₁ * ρ₀) = 0 := by
    rw [map_mul, hη₁]
    split_ifs with ht
    · rw [ht, hη₀, mul_zero]
    · rw [zero_mul]
  have hzero : u x (ρ₁ * ρ₀) = 0 := by
    simp [hu, hη, hψ]
  have htrace : (u x ρ₁).trace = μ₀ := by
    rw [hu, trace_reindex_self]
    simp [hψ, hη₁, Matrix.trace_fromBlocks]
  rw [hval x hzero, htrace, det_comp_map_of_eq_reindex_fromBlocks_diagonal B (hu x), mul_comm,
    mul_assoc]

/-- *Gluing Ribet's elements.* In the setting of
{name}`TauCeti.exists_ribet_element_of_tied_rows_of_blocks`, let $`k \in O[G]` act as $`0` on every
block $`\psi x` and as $`1` on every character $`\eta t`, and let $`q_0 \in O[G]` act as {lean}`μ₀`
on {lean}`η t₀` and as $`0` on the other characters. Let {lean}`B₀` and the $`M(m)` ($`m \in I`) be
square matrices whose rows are tied as in that theorem, and $`c m \in O` weights. Then some
$`f \in S` has $`f \cdot (x \mapsto \det(u(x, w))) \in \mathcal{J}` for every $`w` in the left ideal
spanned by {lean}`y`, and at every $`x \in \mathcal{X}` takes the value
$`\sum_m c(m) \cdot (\mu_0 \cdot \det(\psi(x, B_0)) \cdot \prod_t \det(\eta(t, M(m))))`: the block
is read on {lean}`B₀` and the characters on the $`M(m)`. -/
theorem exists_ribet_element_sum_of_tied_rows_of_blocks {r T I : Type*} [Fintype r]
    [DecidableEq r] [Fintype T] [DecidableEq T] [Fintype I] {e : r ⊕ T ≃ σ}
    (u : Y → MonoidAlgebra O G →ₐ[O] Matrix σ σ O) (S : Subalgebra O (Y → L))
    (hS : ∀ (g : G) (k : ℕ), (fun x ↦ algebraMap O L ((u x (single g 1)).charpoly.coeff k)) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → MonoidAlgebra O G) (ρ₀ : MonoidAlgebra O G)
    {𝓧 : Set Y} (ψ : 𝓧 → MonoidAlgebra O G →ₐ[O] Matrix r r O)
    (η : T → MonoidAlgebra O G →ₐ[O] O)
    (hu : ∀ (x : 𝓧) (w : MonoidAlgebra O G),
      u x w = reindex e e (fromBlocks (ψ x w) 0 0 (diagonal fun t ↦ η t w)))
    (t₀ : T) (hη₀ : η t₀ ρ₀ = 0) {k : MonoidAlgebra O G} (hkψ : ∀ x : 𝓧, ψ x k = 0)
    (hkη : ∀ t, η t k = 1) {q₀ : MonoidAlgebra O G} {μ₀ : O}
    (hq₀ : ∀ t, η t q₀ = if t = t₀ then μ₀ else 0) (B₀ : Matrix N N (MonoidAlgebra O G))
    (hB₀ : ∀ i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (B₀ *ᵥ y) i = a + z * ρ₀)
    (c : I → O) (M : I → Matrix N N (MonoidAlgebra O G))
    (hM : ∀ m i, ∃ a ∈ Submodule.span (MonoidAlgebra O G)
        {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y), (M m *ᵥ y) i = a + z * ρ₀) :
    ∃ f ∈ S, (∀ w ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        f * (fun x ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, f x = algebraMap O L (∑ m, c m *
        (μ₀ * (comp N N r r O (B₀.map (ψ x))).det * ∏ t, ((M m).map (η t)).det)) := by
  -- For each `m`, the matrix `(1 - k) B₀ + k M m` has tied rows; it is `B₀` on the blocks and
  -- `M m` on the characters, and Ribet's element for it with `ρ₁ = k q₀` is `f m`.
  have hrows (m : I) (i : N) : ∃ a ∈ Submodule.span (MonoidAlgebra O G)
      {w | ∀ g : G, (fun x ↦ algebraMap O L (u x (w * single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ Submodule.span (MonoidAlgebra O G) (Set.range y),
        (((1 - k) • B₀ + k • M m) *ᵥ y) i = a + z * ρ₀ := by
    obtain ⟨a, ha, z, hz, h⟩ := hB₀ i
    obtain ⟨a', ha', z', hz', h'⟩ := hM m i
    refine ⟨(1 - k) * a + k * a', add_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ ha'), (1 - k) * z + k * z', add_mem (Submodule.smul_mem _ _ hz)
      (Submodule.smul_mem _ _ hz'), ?_⟩
    have hcomb : (((1 - k) • B₀ + k • M m) *ᵥ y) i = (1 - k) * (B₀ *ᵥ y) i + k * (M m *ᵥ y) i := by
      simp [add_mulVec, smul_mulVec]
    rw [hcomb, h, h']
    noncomm_ring
  have hψ₁ (x : 𝓧) : ψ x (k * q₀) = 0 := by rw [map_mul, hkψ, zero_mul]
  have hη₁ (t : T) : η t (k * q₀) = if t = t₀ then μ₀ else 0 := by rw [map_mul, hkη, one_mul, hq₀]
  choose f hfS hf𝒥 hf using fun m ↦ exists_ribet_element_of_tied_rows_of_blocks u S hS 𝒥 y ρ₀
    (k * q₀) ((1 - k) • B₀ + k • M m) (hrows m) ψ η hu hψ₁ t₀ hη₁ hη₀
  refine ⟨∑ m, c m • f m, sum_mem fun m _ ↦ S.smul_mem (hfS m) (c m), fun v hv ↦ ?_, fun x ↦ ?_⟩
  · rw [Finset.sum_mul]
    exact sum_mem fun m _ ↦ by
      simpa only [smul_mul_assoc] using 𝒥.smul_of_tower_mem (c m) (hf𝒥 m v hv)
  · have hblock (m : I) : ((1 - k) • B₀ + k • M m).map (ψ x) = B₀.map (ψ x) := by
      ext i j
      simp [hkψ]
    have hchar (m : I) (t : T) :
        (((1 - k) • B₀ + k • M m).map (η t)).det = ((M m).map (η t)).det := by
      congr 1
      ext i j
      simp [hkη]
    rw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, hf m x, hblock]
    simp only [hchar, Algebra.smul_def, map_mul]

/-! ### Ribet's element for tied rows over $`R_J = O[X_j]` -/

section FirstOrder

variable {O L Y G J K σ ι : Type*} [CommRing O] [CommRing L] [Algebra O L] [Monoid G]
  [Fintype σ] [DecidableEq σ] {S : Subalgebra O (Y → MvPolynomial J L)}
  {𝒥 : Submodule S (Y → MvPolynomial J L)} {u : Y → G → Matrix σ σ O} {p : O} {κ : K → J}
  {τ φ : K → G} {ε : J → Polynomial O}
  {U : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix σ σ (MvPolynomial J O)}

/-- *Tied rows against a trace ideal.* In the setting of {name}`TauCeti.IsTraceIdeal.tieIdeal_le`,
let $`z(g)` give coordinates of every $`u(x, g) - 1` in the $`u(x, \operatorname{gen}(i)) - 1`. If
the row {lean}`r` is tied for the $`\operatorname{gen}(i)` and the tie ideal for {lean}`ρ₀`, then
$`\sum_i r(i) (\operatorname{gen}(i) - 1)` is the sum of an element of the left ideal spanned by the
$`w` whose trace families, read over {lean}`L`, lie in {lean}`𝒥`, and of $`c \rho_0` for some $`c`
in the left ideal spanned by the $`\operatorname{gen}(i) - 1`: the row hypothesis of
{name}`TauCeti.exists_ribet_element_of_tied_rows`. -/
theorem exists_sum_mul_eq_add_mul_of_mem_tiedRows [Fintype ι]
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) {gen : ι → G}
    {z : G → ι → O} (hz : ∀ g x, u x g - 1 = ∑ i, z g i • (u x (gen i) - 1))
    {ρ₀ : (MvPolynomial J O)[G]} {r : ι → (MvPolynomial J O)[G]}
    (hr : r ∈ MonoidAlgebra.tiedRows gen (tieIdeal U p κ τ φ ε ρ₀)) :
    ∃ a ∈ Submodule.span (MvPolynomial J O)[G] {w | ∀ g : G,
        (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (w * single g 1)).trace) ∈ 𝒥},
      ∃ c ∈ Submodule.span (MvPolynomial J O)[G]
        (Set.range fun i ↦ single (gen i) (1 : MvPolynomial J O) - 1),
        ∑ i, r i * (single (gen i) 1 - 1) = a + c * ρ₀ := by
  obtain ⟨a, ha, _, ⟨m, hm, rfl⟩, hsum⟩ :=
    Submodule.mem_sup.1 (h𝒥.tieIdeal_le hU ρ₀ (MonoidAlgebra.mem_tiedRows.1 hr))
  -- `m` acts as some `m'` in the left ideal of the `gen i - 1`, and `(m - m') ρ₀` acts as `0`.
  obtain ⟨m', hm', hmm'⟩ := exists_mem_span_forall_map_eq_sub_augmentation hU hz m
  have hker : (m - m') * ρ₀ ∈ Submodule.span (MvPolynomial J O)[G] {w | ∀ g : G,
      (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (w * single g 1)).trace) ∈ 𝒥} := by
    refine Submodule.subset_span fun g ↦ ?_
    have h0 : (fun x ↦ MvPolynomial.map (algebraMap O L)
        (U x ((m - m') * ρ₀ * single g 1)).trace) = 0 := by
      ext1 x
      simp [hmm' x, RingHom.mem_ker.1 hm]
    rw [h0]
    exact 𝒥.zero_mem
  refine ⟨a + (m - m') * ρ₀, add_mem ha hker, m', hm', ?_⟩
  rw [← hsum, LinearMap.mulRight_apply, sub_mul, add_assoc, sub_add_cancel]

/-- *Ribet's element for the tied rows of the block and of the characters.* Let $`u(x, g)`
($`x \in Y`, $`g \in G`) be matrices over {lean}`O` with coordinates $`z(g)` in the
$`u(x, \operatorname{gen}(i)) - 1`, extended to $`U x : R_J[G] \to M_{\sigma}(R_J)`,
$`R_J = O[X_j]`, and let {lean}`𝒥` be a trace ideal for the $`u(x, g)` read over {lean}`L`, for
{lean}`p`, the $`\tau k`, $`\varphi k`, the indices $`\kappa k` and the $`\varepsilon j`. Suppose
that on a finite $`\mathcal{X} \subseteq Y` every $`U(x)` is, after reindexing along {lean}`e`, the
block sum of $`\psi x` and of characters $`\eta t`, with {lean}`η t₀` trivial, and that $`\gamma x`
acts on $`\psi x` by a scalar $`y x \in O` with $`y(x) - 1` a unit and trivially on every character.
Let $`q_0 \in R_J[G]` act as {lean}`μ₀` on {lean}`η t₀` and as $`0` on the other characters, and let
{lean}`B₀` and the $`M(m)` ($`m \in I`) be square matrices whose rows are tied
({name}`TauCeti.MonoidAlgebra.tiedRows`) for the $`\operatorname{gen}(i)` and the tie ideal of the
tied normalizer of $`(\gamma', a', c_1)`, and $`c m \in R_J` weights. Then some $`f \in S`
multiplies every family $`x \mapsto \det(\sum_g \theta_g (u(x, g) - 1))`, $`\theta` a finitely
supported function from $`G` to $`O`, read over {lean}`L`, into {lean}`𝒥`, and at every
$`x \in \mathcal{X}` takes the value
$`\sum_m c(m) \cdot (\mu_0 \cdot \det(\psi(x, B_0)) \cdot \prod_t \det(\eta(t, M(m))))`, read over
{lean}`L`. -/
theorem exists_ribet_element_sum_of_isTraceIdeal {r T I : Type*} [Fintype r] [DecidableEq r]
    [Fintype T] [DecidableEq T] [Fintype I] [Fintype ι] [DecidableEq ι] {e : r ⊕ T ≃ σ}
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) {gen : ι → G}
    {z : G → ι → O} (hz : ∀ g x, u x g - 1 = ∑ i, z g i • (u x (gen i) - 1)) {𝓧 : Set Y}
    [Finite 𝓧] (ψ : 𝓧 → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix r r (MvPolynomial J O))
    (η : T → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O)
    (hu : ∀ (x : 𝓧) (v : (MvPolynomial J O)[G]),
      U x v = reindex e e (fromBlocks (ψ x v) 0 0 (diagonal fun t ↦ η t v)))
    (t₀ : T) (hη₀ : ∀ g, η t₀ (single g 1) = 1) (γ : 𝓧 → G) (y : 𝓧 → O)
    (hψγ : ∀ x, ψ x (single (γ x) 1) = y x • 1) (hy : ∀ x, IsUnit (y x - 1))
    (hηγ : ∀ x t, η t (single (γ x) 1) = 1) (γ' a' : G) (c₁ : O) {q₀ : (MvPolynomial J O)[G]}
    {μ₀ : MvPolynomial J O} (hq₀ : ∀ t, η t q₀ = if t = t₀ then μ₀ else 0)
    (B₀ : Matrix ι ι (MvPolynomial J O)[G])
    (hB₀ : ∀ i, B₀ i ∈ MonoidAlgebra.tiedRows gen
      (tieIdeal U p κ τ φ ε (tiedNormalizer γ' a' c₁)))
    (c : I → MvPolynomial J O) (M : I → Matrix ι ι (MvPolynomial J O)[G])
    (hM : ∀ m i, M m i ∈ MonoidAlgebra.tiedRows gen
      (tieIdeal U p κ τ φ ε (tiedNormalizer γ' a' c₁))) :
    ∃ f ∈ S, (∀ θ : G →₀ O, f * (fun x ↦ MvPolynomial.C
        (algebraMap O L (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, f x = MvPolynomial.map (algebraMap O L) (∑ m, c m * (μ₀ *
        (comp ι ι r r (MvPolynomial J O) (B₀.map (ψ x))).det * ∏ t, ((M m).map (η t)).det)) := by
  obtain ⟨k, hkψ, hkη⟩ := exists_forall_map_eq_zero_and_forall_map_eq_one ψ η γ
    (fun x ↦ algebraMap O _ (y x)) (fun x ↦ by rw [algebraMap_smul, hψγ])
    (fun x ↦ by simpa using (hy x).map (algebraMap O (MvPolynomial J O))) hηγ
  have hη₀ρ : η t₀ (tiedNormalizer γ' a' c₁) = 0 := by
    simpa [hη₀] using AlgHom.map_tiedNormalizer_of_eq_one ((η t₀).restrictScalars O) (hη₀ γ') a' c₁
  -- `S` and `𝒥` over `R_J`, which acts on `L[X_j]` through `MvPolynomial.map`.
  let _ : Algebra (MvPolynomial J O) (MvPolynomial J L) := MvPolynomial.algebraMvPolynomial
  obtain ⟨S', 𝒥', mem_S', mem_𝒥'⟩ := h𝒥.exists_mvPolynomial_subalgebra_submodule
  have hS' (g : G) (n : ℕ) : (fun x ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
      ((U x (single g 1)).charpoly.coeff n)) ∈ S' := by
    rw [mem_S', MvPolynomial.algebraMap_def]
    exact h𝒥.map_charpoly_coeff_mem hU g n
  -- Tied rows give the row hypothesis of Ribet's element, whose `w` for `𝒥'` are those for `𝒥`.
  have hrow {R : Matrix ι ι (MvPolynomial J O)[G]} (hR : ∀ i, R i ∈ MonoidAlgebra.tiedRows gen
      (tieIdeal U p κ τ φ ε (tiedNormalizer γ' a' c₁))) (i : ι) :
      ∃ a ∈ Submodule.span (MvPolynomial J O)[G] {w | ∀ g : G, (fun x ↦ algebraMap
          (MvPolynomial J O) (MvPolynomial J L) (U x (w * single g 1)).trace) ∈ 𝒥'},
        ∃ c ∈ Submodule.span (MvPolynomial J O)[G]
          (Set.range fun i ↦ single (gen i) (1 : MvPolynomial J O) - 1),
          (R *ᵥ fun i ↦ single (gen i) 1 - 1) i = a + c * tiedNormalizer γ' a' c₁ := by
    simpa only [mulVec, dotProduct, MvPolynomial.algebraMap_def, mem_𝒥'] using
      exists_sum_mul_eq_add_mul_of_mem_tiedRows h𝒥 hU hz (hR i)
  obtain ⟨f, hfS, hf𝒥, hf⟩ := exists_ribet_element_sum_of_tied_rows_of_blocks U S' hS' 𝒥'
    (fun i ↦ single (gen i) 1 - 1) (tiedNormalizer γ' a' c₁) ψ η hu t₀ hη₀ρ hkψ hkη hq₀ B₀
    (hrow hB₀) c M fun m ↦ hrow (hM m)
  refine ⟨f, (mem_S' f).1 hfS, fun θ ↦ ?_, fun x ↦ by rw [hf x, MvPolynomial.algebraMap_def]⟩
  obtain ⟨v, hv, hUv⟩ := exists_mem_span_forall_map_eq_linearCombination hU hz θ
  have hdet : (fun x ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L) (U x v).det) =
      fun x ↦ MvPolynomial.C
        (algebraMap O L (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det) := by
    ext1 x
    rw [hUv x, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [MvPolynomial.algebraMap_eq]
  rw [← hdet]
  exact (mem_𝒥' _).1 (hf𝒥 v hv)

end FirstOrder

end TauCeti
