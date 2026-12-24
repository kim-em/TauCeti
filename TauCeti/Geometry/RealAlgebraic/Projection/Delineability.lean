/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Geometry.RealAlgebraic.Projection.Collins
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Collins delineability

Let $`F` be a finite family of polynomials in one distinguished variable over a commutative ring
$`R`, and let $`\varphi(x)`, ring homomorphisms from $`R` to $`\mathbb{R}`, be a family of
specializations parametrized by a preconnected space $`X`. If the elements of the Collins projection
{name}`Finset.collinsProjection` of $`F` depend continuously on $`x` after specialization, and the
set of those that vanish does not depend on $`x`, then the specialized family $`p` mapped along
$`\varphi(x)`, $`p \in F`, has a delineation over $`X`: a common stack of continuous, strictly
ordered root functions on whose sections and sectors every member is sign-invariant
({name}`TauCeti.Delineation`).

The main case is $`R = \operatorname{MvPolynomial}(\operatorname{Fin}(n), A)` for a coefficient map
$`\varphi`, a ring homomorphism from $`A` to $`\mathbb{R}`,, specialized at the points $`x` of a
preconnected set $`S \subseteq \mathbb{R}^n` by the map {name}`MvPolynomial.eval₂Hom` of $`\varphi`
and $`x`. This is Collins' delineability theorem: if every element of the projection is
sign-invariant on $`S`, the family is delineable over $`S`. Taking $`A = \mathbb{R}` and
{forward_lean}`φ = RingHom.id ℝ` gives real families; taking $`A = \mathbb{Z}` and
{forward_lean}`φ = Int.castRingHom ℝ` gives integer families whose projection is computed over
$`\mathbb{Z}`. Nothing is assumed about the formal leading coefficients, which may vanish on $`S`,
nor are nullified members excluded: the reducta in the projection account for both. No
semialgebraicity of $`S` is needed. Only the zero pattern of the projection is used, not its signs.

## Main results

* {forward}`TauCeti.nonempty_delineation_of_collinsProjection`: a family of specializations along
  which the Collins projection is continuous and has a constant zero pattern delineates the family.
* {forward}`TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`: *Collins
  delineability* over a preconnected subset of $`\mathbb{R}^n` on which the projection is
  sign-invariant.
* {forward}`TauCeti.nonempty_delineation_image_finSuccEquiv_map_of_signInvariant_collinsProjection`:
  delineability after mapping the coefficients of a multivariate family into $`\mathbb{R}`.

## References

* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Lecture Notes in Computer Science 33 (1975), 134–183.
* S. Basu, R. Pollack, M.-F. Roy, _Algorithms in Real Algebraic Geometry_, second edition,
  Section 5.1 (Theorem 5.16) and Chapter 11.
* D. Jovanović, _Solving Non-Linear Arithmetic_, dissertation, New York University, 2012,
  Definition 2.5 and Theorem 2.6.
-/

public section

open Polynomial

namespace TauCeti

section General

variable {R X : Type*} [CommRing R] [TopologicalSpace X] [PreconnectedSpace X] {F : Finset R[X]}

/-- *Delineability from the Collins projection.* Let $`\varphi(x)`, ring homomorphisms from $`R` to
$`\mathbb{R}`, be specializations parametrized by a preconnected space {name}`X`. If every element
of the Collins projection of {lean}`F` specializes continuously in $`x`, and whether it specializes
to zero does not depend on $`x`, then the specialized family $`p` mapped along $`\varphi(x)`,
$`p \in F`, has a delineation over {name}`X`. -/
theorem nonempty_delineation_of_collinsProjection (φ : X → R →+* ℝ)
    (hcont : ∀ a ∈ F.collinsProjection, Continuous fun x ↦ φ x a)
    (hzero : ∀ a ∈ F.collinsProjection, ∀ x y, φ x a = 0 ↔ φ y a = 0) :
    Nonempty (Delineation fun (p : F) x ↦ p.val.map (φ x)) := by
  refine nonempty_delineation (fun p i ↦ ?_) (fun p ↦ ?_)
    (fun p x y ↦ Finset.natDegree_map_eq_of_collinsProjection
        (fun a ha ↦ hzero a ha x y) p.property)
    (fun p x y ↦ ?_)
    fun p q _ x y ↦
      Finset.natDegree_gcd_map_eq_of_collinsProjection (fun a ha ↦ hzero a ha x y) p.property
          q.property
  · -- the coefficients up to the degree are elements of the projection, the others vanish
    simp only [coeff_map]
    rcases le_or_gt i p.val.natDegree with hi | hi
    · exact hcont _ (Finset.coeff_mem_collinsProjection p.property p.val.self_mem_reducta hi)
    · simpa [coeff_eq_zero_of_natDegree_lt hi] using continuous_const
  · by_cases h : ∃ x, p.val.map (φ x) = 0
    · obtain ⟨x, hx⟩ := h
      exact .inl fun y ↦
        (Finset.map_eq_zero_iff_of_collinsProjection (fun a ha ↦ hzero a ha x y) p.property).1 hx
    · exact .inr fun x hx ↦ h ⟨x, hx⟩
  · -- count distinct complex roots after composing with the injective map `ℝ → ℂ`
    have hzero' (a) (ha : a ∈ F.collinsProjection) :
        (algebraMap ℝ ℂ).comp (φ x) a = 0 ↔ (algebraMap ℝ ℂ).comp (φ y) a = 0 := by
      simpa using hzero a ha x y
    simpa only [aroots, map_map] using
      Finset.card_roots_toFinset_map_eq_of_collinsProjection hzero' p.property

end General

section MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {S : Set (Fin n → ℝ)}

/-- *Collins delineability.* Let {lean}`F` be a finite family of polynomials in one distinguished
variable whose coefficients are polynomials over {lean}`A` in the base coordinates, and let
{lean}`φ : A →+* ℝ`. If every element of the Collins projection of {lean}`F` is sign-invariant,
after evaluation along {lean}`φ`, on a preconnected set $`S \subseteq \mathbb{R}^n`, then the family
of fibers $`p` mapped along {name}`MvPolynomial.eval₂Hom` of {lean}`φ` and $`x`, $`p \in F`,
$`x \in S`, has a delineation over {lean}`S`.

Only the zero pattern of the projection on {lean}`S` is used; see
{name}`TauCeti.nonempty_delineation_of_collinsProjection`. -/
theorem nonempty_delineation_of_signInvariant_collinsProjection (hS : IsPreconnected S)
    (h : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S) :
    Nonempty (Delineation fun (p : F) (x : S) ↦ p.val.map (MvPolynomial.eval₂Hom φ x.val)) := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  refine nonempty_delineation_of_collinsProjection (fun x : S ↦ MvPolynomial.eval₂Hom φ x.val)
    (fun q _ ↦ ?_) fun q hq x y ↦ ?_
  · simp only [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp continuous_subtypeVal
  · simpa only [MvPolynomial.coe_eval₂Hom, sign_eq_zero_iff] using
      (congrArg (· = 0) (signInvariant_def.1 (h q hq) x x.property y y.property)).to_iff

/-- *Delineability of families mapped to $`\mathbb{R}`.* Let {lean}`P` be a finite family of
polynomials in the variables $`X 0, \ldots, X n` over {lean}`A`, and let {lean}`φ : A →+* ℝ`. If
every element of the Collins projection computed over {lean}`A`, with
{lean}`(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) A)` singled out, is sign-invariant after
evaluation along {lean}`φ` on a preconnected set $`S \subseteq \mathbb{R}^n`, then the family
obtained by mapping {lean}`P` to $`\mathbb{R}` and singling out
{lean}`(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) A)` has a delineation over {lean}`S`. -/
theorem nonempty_delineation_image_finSuccEquiv_map_of_signInvariant_collinsProjection
    [DecidableEq (MvPolynomial (Fin n) A)[X]] [DecidableEq (MvPolynomial (Fin n) ℝ)[X]]
    {P : Finset (MvPolynomial (Fin (n + 1)) A)}
    (hS : IsPreconnected S)
    (h : ∀ q ∈ (P.image (MvPolynomial.finSuccEquiv A n)).collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S) :
    Nonempty (Delineation fun (p : P.image fun f ↦ MvPolynomial.finSuccEquiv ℝ n (f.map φ))
      (x : S) ↦ p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val)) := by
  classical
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS h
  -- The two families have the same members: specializing the mapped image of `f` at `x` is
  -- specializing the image of `f` along `φ` at `x`.
  have hspec (f : MvPolynomial (Fin (n + 1)) A) (x : S) :
      (MvPolynomial.finSuccEquiv ℝ n (f.map φ)).map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val) =
        (MvPolynomial.finSuccEquiv A n f).map (MvPolynomial.eval₂Hom φ x.val) := by
    simp only [MvPolynomial.finSuccEquiv_map, Polynomial.map_map]
    congr 1
    ext <;> simp
  refine D.nonempty_of_forall_exists_eq (fun q ↦ ?_) fun p ↦ ?_
  · obtain ⟨f, hf, hq⟩ := Finset.mem_image.1 q.property
    exact ⟨⟨_, Finset.mem_image_of_mem _ hf⟩, fun x ↦ hq ▸ hspec f x⟩
  · obtain ⟨f, hf, hp⟩ := Finset.mem_image.1 p.property
    exact ⟨⟨_, Finset.mem_image_of_mem _ hf⟩, fun x ↦ hp ▸ hspec f x⟩

end MvPolynomial

end TauCeti
