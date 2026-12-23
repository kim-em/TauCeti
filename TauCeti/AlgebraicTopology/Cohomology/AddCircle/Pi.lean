/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Exterior
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Topology.Homeomorph.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree-$`q` integral cohomology of a torus is the $`q`-th exterior power of its $`H^1`

For $`p > 0` and $`n : \mathbb{N}`, let $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`
be the torus of $`n` additive circles, and write $`H^q(T^n)` for its singular cohomology with
coefficients in $`\mathbb{Z}`. This file proves that the cup product of classes of degree one
identifies each $`H^q(T^n)` with $`\bigwedge^q H^1(T^n)`:

* the cup square of every class of degree one vanishes ({forward}`AddCircle.singularCup_self_pi`),
  so the iterated cup product $`a_0 \smile (a_1 \smile (\cdots \smile a_{q-1}))` of $`q` classes of
  degree one induces a linear map $`\bigwedge^q H^1(T^n) \to H^q(T^n)`
  ({name}`TopCat.singularCupExteriorPower`);
* $`H^q(T^n)` is free of rank $`\binom{n}{q}` ({forward}`AddCircle.finrank_singularCohomology_pi`);
* the map $`\bigwedge^q H^1(T^n) \to H^q(T^n)` is bijective
  ({forward}`AddCircle.bijective_singularCupExteriorPower_pi`), which gives the isomorphism
  {forward}`AddCircle.singularCohomologyPiExteriorPowerEquiv`.

The proof is by induction on $`n`, splitting $`T^{n+1}` as $`(\mathbb{R} / p\mathbb{Z}) \times T^n`
by $`x \mapsto (x_0, \operatorname{Fin.tail}(x))`. On a product with a circle every class of degree
$`q + 1` is
$`\operatorname{pr}_2^* b + \operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* c` for
classes $`b` and $`c` of $`T^n` and the angular class $`\theta_p` of the circle, and the classes
$`\operatorname{pr}_2^* (b(i))` and
$`\operatorname{pr}_1^* \theta_p \smile \operatorname{pr}_2^* (c(j))` form a basis when $`b` and
$`c` run over bases ({name}`TopCat.singularCohomologyAddCircleProdBasis`). This gives the rank
$`\binom{n+1}{q+1} = \binom{n}{q+1} + \binom{n}{q}`, and it shows that the iterated cup products of
classes of degree one span $`H^q(T^{n+1})`, since $`\operatorname{pr}_2^*` and the cup product with
$`\operatorname{pr}_1^* \theta_p` send such products to such products. A surjection between free
modules of the same finite rank is bijective. The vanishing of the squares uses the same
decomposition in degree one, where $`c` is a multiple of the unit class, together with
$`\theta_p \smile \theta_p = 0`.

These are linear isomorphisms, one in each degree, and together they are multiplicative: the cup
product of $`a \in H^q(T^n)` and $`b \in H^r(T^n)` corresponds to the product, in the exterior
algebra on $`H^1(T^n)`, of the elements corresponding to $`a` and $`b`
({forward}`AddCircle.coe_singularCohomologyPiExteriorPowerEquiv_symm_singularCup`). This is the
statement that the cohomology ring of $`T^n` is the exterior algebra on $`H^1(T^n)`, read degree by
degree; no ring structure on the direct sum of the cohomology groups is constructed here.

## Main results

* {forward}`AddCircle.singularCup_self_pi`: $`a \smile a = 0` for every
  $`a \in H^1(T^n; \mathbb{Z})`.
* {forward}`AddCircle.span_range_singularCupMultilinear_pi`: the iterated cup products of classes of
  degree one span $`H^q(T^n; \mathbb{Z})`.
* {forward}`AddCircle.nonempty_basis_singularCohomology_pi`,
  {forward}`AddCircle.free_singularCohomology_pi`,
  {forward}`AddCircle.finite_singularCohomology_pi`,
  {forward}`AddCircle.finrank_singularCohomology_pi`: $`H^q(T^n; \mathbb{Z})` is free of rank
  $`\binom{n}{q}`.
* {forward}`AddCircle.bijective_singularCupExteriorPower_pi`,
  {forward}`AddCircle.singularCohomologyPiExteriorPowerEquiv`: the cup product identifies
  $`\bigwedge^q H^1(T^n; \mathbb{Z})` with $`H^q(T^n; \mathbb{Z})` as $`\mathbb{Z}`-modules.
* {forward}`AddCircle.coe_singularCohomologyPiExteriorPowerEquiv_symm_singularCup`: these
  identifications carry the cup product to the product of the exterior algebra.
* {forward}`AddCircle.coe_singularCohomologyPiExteriorPowerEquiv_symm_singularCohomologyZeroOne`,
  {forward}`AddCircle.coe_singularCohomologyPiExteriorPowerEquiv_one_symm`: in degrees zero and one
  they send the unit class to $`1` and a class of degree one to itself.
* {forward}`AddCircle.singularCohomologyMap_pi_eq_det_smul`: a self-map of $`T^n` acts on
  $`H^n(T^n; \mathbb{Z})` by the determinant of its action on $`H^1(T^n; \mathbb{Z})`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 3.16 (the cohomology ring of a torus is an exterior algebra) and Theorem 3.15 (the
  Künneth formula).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopCat

-- The cohomology of products with circles is developed over a commutative ring `k`, with the
-- linear structure of `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the
-- `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

namespace AddCircle

variable (p : ℝ)

section Split

/-! ### Splitting off the first circle factor -/

/-- Splitting off the first circle factor of the torus,
{lean}`fun (x : Fin (n + 1) → AddCircle p) ↦ (x 0, Fin.tail x)`, with inverse
{lean}`fun (a, x) ↦ (Fin.cons a x : Fin (n + 1) → AddCircle p)`. -/
private def piSplitIso (n : ℕ) :
    TopCat.of (Fin (n + 1) → AddCircle p) ≅
      TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p) :=
  TopCat.isoOfHomeo (Fin.consHomeomorph fun _ : Fin (n + 1) ↦ AddCircle p).symm

/-- Splitting off the first circle factor identifies the cohomology of
$`(\mathbb{R} / p\mathbb{Z}) \times T^n` with that of $`T^{n+1}`. -/
private def piSplitEquiv (n q : ℕ) :
    (TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q ≃ₗ[ℤ]
      (TopCat.of (Fin (n + 1) → AddCircle p)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q :=
  ((TauCeti.singularCohomologyFunctor _ ℤ _ q).mapIso (piSplitIso p n).op).toLinearEquiv

private lemma piSplitEquiv_apply (n q : ℕ)
    (φ : (TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :
    piSplitEquiv p n q φ = TopCat.singularCohomologyMap (piSplitIso p n).hom q φ :=
  (rfl)

/-- The torus $`\operatorname{Fin}(0) \to \mathbb{R} / p\mathbb{Z}` is a point, so its cohomology
vanishes in positive degrees. -/
private lemma subsingleton_singularCohomology_pi_zero (q : ℕ) :
    Subsingleton ((TopCat.of (Fin 0 → AddCircle p)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (q + 1)) :=
  haveI : Unique (TopCat.of (Fin 0 → AddCircle p)) := Pi.uniqueOfIsEmpty _
  ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_point _ _ _ _ q.succ_ne_zero)

end Split

variable [Fact (0 < p)]

section Square

/-! ### The squares of classes of degree one -/

/-- *The cup square of a class of degree one on a torus vanishes*: $`a \smile a = 0` for every
$`a \in H^1(T^n; \mathbb{Z})`, where $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
@[simp]
theorem singularCup_self_pi (n : ℕ)
    (a : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    (TopCat.of (Fin n → AddCircle p)).singularCup ℤ (λ_ _).inv (λ_ _).hom 1 1 2 rfl a a = 0 := by
  induction n with
  | zero =>
    have := subsingleton_singularCohomology_pi_zero p 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    -- `a` is pulled back from `(ℝ / pℤ) × Tⁿ`, where it decomposes as `pr₂^* b + pr₁^* θ ⌣ pr₂^* c`
    obtain ⟨ψ, rfl⟩ := (piSplitEquiv p n 1).surjective a
    rw [piSplitEquiv_apply, singularCup_naturality]
    obtain ⟨b, c, rfl⟩ : ∃ b c, ψ = TopCat.singularCohomologyMap (snd _ _) 1 b +
        (TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p)).singularCup ℤ (λ_ _).inv
          (λ_ _).hom 1 0 1 (add_comm 1 0)
          (TopCat.singularCohomologyMap (fst _ _) 1 (angularClass p))
          (TopCat.singularCohomologyMap (snd _ _) 0 c) :=
      ⟨_, _, (singularCohomologyMap_snd_add_singularCup_addCircle (𝟙_ (ModuleCat.{0} ℤ)) _
        (0 : AddCircle p) ψ).symm⟩
    -- `c` is a multiple of the unit class, since the torus is path-connected
    rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (0 : Fin n → AddCircle p) c]
    rw [singularCup_singularCohomologyMap_snd_add_singularCup (m := 1) (m' := 1) (n := 2) (s := 1)
      (add_comm 1 0) (add_comm 1 0) rfl rfl (angularClass p) (singularCup_angularClass_self p),
      ih b]
    simp

end Square

section Span

/-! ### The cup products of classes of degree one span -/

/-- *The cohomology of a torus is generated by classes of degree one*: the iterated cup products of
{lean}`q` classes of degree one span $`H^q(T^n; \mathbb{Z})`, where
$`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
theorem span_range_singularCupMultilinear_pi : ∀ n q : ℕ,
    Submodule.span ℤ (Set.range
      ((TopCat.of (Fin n → AddCircle p)).singularCupMultilinear ℤ q)) = ⊤
  | n, 0 => by
    refine eq_top_iff.2 fun u _ ↦ ?_
    rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (0 : Fin n → AddCircle p) u]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Fin.elim0, TopCat.singularCupMultilinear_zero_apply _ _⟩)
  | 0, q + 1 => by
    have := subsingleton_singularCohomology_pi_zero p q
    exact eq_top_iff.2 fun u _ ↦ (Subsingleton.elim u 0).symm ▸ Submodule.zero_mem _
  | n + 1, q + 1 => by
    refine eq_top_iff.2 fun φ _ ↦ ?_
    obtain ⟨ψ, rfl⟩ := (piSplitEquiv p n (q + 1)).surjective φ
    rw [piSplitEquiv_apply]
    refine TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear _ _ ?_
    rw [← singularCohomologyMap_snd_add_singularCup_addCircle (𝟙_ (ModuleCat.{0} ℤ)) _
      (0 : AddCircle p) ψ]
    refine Submodule.add_mem _
      (TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear _ _ ?_)
      (TopCat.singularCup_mem_span_range_singularCupMultilinear _ _
        (TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear _ _ ?_))
    · rw [span_range_singularCupMultilinear_pi n (q + 1)]; exact Submodule.mem_top
    · rw [span_range_singularCupMultilinear_pi n q]; exact Submodule.mem_top

/-- The cup product map $`\bigwedge^q H^1(T^n; \mathbb{Z}) \to H^q(T^n; \mathbb{Z})` is surjective,
where $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
theorem surjective_singularCupExteriorPower_pi (n q : ℕ) :
    Function.Surjective (TopCat.singularCupExteriorPower ℤ (singularCup_self_pi p n) q) := by
  rw [← LinearMap.range_eq_top, TopCat.range_singularCupExteriorPower,
    span_range_singularCupMultilinear_pi]

end Span

section Rank

/-! ### Bases and ranks -/

-- Instance search finds `AddCommGroup.toIntModule` on a product of `ℤ`-modules before
-- `Prod.instModule`, the structure of the product basis `Module.Basis.prod`.
attribute [local instance 1100] Prod.instModule

/-- *The cohomology of a torus is free of rank $`\binom{n}{q}`*: $`H^q(T^n; \mathbb{Z})` has a basis
indexed by $`\operatorname{Fin}\binom{n}{q}`, where
$`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
theorem nonempty_basis_singularCohomology_pi : ∀ n q : ℕ,
    Nonempty (Module.Basis (Fin (n.choose q)) ℤ
      ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) q))
  | n, 0 => by
    rw [Nat.choose_zero_right]
    exact ⟨(Module.Basis.singleton (Fin 1) ℤ).map
      (TauCeti.singularCohomologyZeroEvalEquiv (0 : Fin n → AddCircle p)).symm⟩
  | 0, q + 1 => by
    have := subsingleton_singularCohomology_pi_zero p q
    rw [Nat.choose_zero_succ]
    exact ⟨Module.Basis.empty _⟩
  | n + 1, q + 1 => by
    -- the basis `(pr₂^* (b i), pr₁^* θ ⌣ pr₂^* (c j))` of `H^(q+1)((ℝ / pℤ) × Tⁿ)`
    obtain ⟨b⟩ := nonempty_basis_singularCohomology_pi n (q + 1)
    obtain ⟨c⟩ := nonempty_basis_singularCohomology_pi n q
    exact ⟨((singularCohomologyAddCircleProdBasis (𝟙_ (ModuleCat.{0} ℤ)) _ (0 : AddCircle p) q
      b c).map (piSplitEquiv p n (q + 1))).reindex
        (finSumFinEquiv.trans (finCongr (by rw [Nat.choose_succ_succ', add_comm])))⟩

instance free_singularCohomology_pi (n q : ℕ) :
    Module.Free ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) q) :=
  .of_basis (nonempty_basis_singularCohomology_pi p n q).some

instance finite_singularCohomology_pi (n q : ℕ) :
    Module.Finite ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ))
      ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :=
  .of_basis (nonempty_basis_singularCohomology_pi p n q).some

/-- $`H^q(T^n; \mathbb{Z})` has rank $`\binom{n}{q}`, where
$`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
@[simp]
theorem finrank_singularCohomology_pi (n q : ℕ) :
    Module.finrank ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) = n.choose q := by
  rw [Module.finrank_eq_card_basis (nonempty_basis_singularCohomology_pi p n q).some,
    Fintype.card_fin]

end Rank

section ExteriorPower

/-! ### The exterior powers -/

/-- *The degree-{lean}`q` cohomology of a torus is the {lean}`q`-th exterior power of its first
cohomology*: the cup product map $`\bigwedge^q H^1(T^n; \mathbb{Z}) \to H^q(T^n; \mathbb{Z})`,
sending $`a_0 \land \cdots \land a_{q-1}` to $`a_0 \smile (a_1 \smile (\cdots \smile a_{q-1}))`, is
bijective, where $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
theorem bijective_singularCupExteriorPower_pi (n q : ℕ) :
    Function.Bijective (TopCat.singularCupExteriorPower ℤ (singularCup_self_pi p n) q) := by
  refine OrzechProperty.bijective_of_surjective_of_finrank_le _
    (surjective_singularCupExteriorPower_pi p n q) ?_
  rw [exteriorPower.finrank_eq, finrank_singularCohomology_pi, finrank_singularCohomology_pi,
    Nat.choose_one_right]

/-- *The degree-{lean}`q` cohomology of a torus is the {lean}`q`-th exterior power of its first
cohomology*: the linear equivalence $`\bigwedge^q H^1(T^n; \mathbb{Z}) \simeq H^q(T^n; \mathbb{Z})`
induced by the cup product, where $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
def singularCohomologyPiExteriorPowerEquiv (n q : ℕ) :
    ⋀[ℤ]^q ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 1) ≃ₗ[ℤ]
      (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) q :=
  LinearEquiv.ofBijective _ (bijective_singularCupExteriorPower_pi p n q)

/-- The equivalence $`\bigwedge^q H^1(T^n; \mathbb{Z}) \simeq H^q(T^n; \mathbb{Z})` is the cup
product map {name}`TopCat.singularCupExteriorPower`. -/
@[simp]
theorem coe_singularCohomologyPiExteriorPowerEquiv (n q : ℕ) :
    ⇑(singularCohomologyPiExteriorPowerEquiv p n q) =
      TopCat.singularCupExteriorPower ℤ (singularCup_self_pi p n) q :=
  (rfl)

/-- The equivalence $`\bigwedge^q H^1(T^n; \mathbb{Z}) \simeq H^q(T^n; \mathbb{Z})` sends
$`a_0 \land \cdots \land a_{q-1}` to the iterated cup product
$`a_0 \smile (a_1 \smile (\cdots \smile a_{q-1}))`. -/
theorem singularCohomologyPiExteriorPowerEquiv_ιMulti (n q : ℕ)
    (v : Fin q → (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    singularCohomologyPiExteriorPowerEquiv p n q (exteriorPower.ιMulti ℤ q v) =
      (TopCat.of (Fin n → AddCircle p)).singularCupMultilinear ℤ q v :=
  TopCat.singularCupExteriorPower_ιMulti _ q v

/-- In degree zero the equivalence $`\bigwedge^0 H^1(T^n; \mathbb{Z}) \simeq H^0(T^n; \mathbb{Z})`
sends $`1` to the unit class. -/
@[simp]
theorem coe_singularCohomologyPiExteriorPowerEquiv_symm_singularCohomologyZeroOne (n : ℕ) :
    (((singularCohomologyPiExteriorPowerEquiv p n 0).symm
        (TopCat.of (Fin n → AddCircle p)).singularCohomologyZeroOne :
        ⋀[ℤ]^0 ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (𝟙_ (ModuleCat.{0} ℤ)) 1)) :
        ExteriorAlgebra ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology
          (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1)) = 1 := by
  have h := singularCohomologyPiExteriorPowerEquiv_ιMulti p n 0 Fin.elim0
  rw [TopCat.singularCupMultilinear_zero_apply] at h
  rw [← h, LinearEquiv.symm_apply_apply]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- In degree one the equivalence $`\bigwedge^1 H^1(T^n; \mathbb{Z}) \simeq H^1(T^n; \mathbb{Z})` is
the identity: it sends the vector {lean}`a` of the exterior algebra to {lean}`a`. -/
@[simp]
theorem coe_singularCohomologyPiExteriorPowerEquiv_one_symm (n : ℕ)
    (a : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    (((singularCohomologyPiExteriorPowerEquiv p n 1).symm a :
        ⋀[ℤ]^1 ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (𝟙_ (ModuleCat.{0} ℤ)) 1)) :
        ExteriorAlgebra ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology
          (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1)) = ExteriorAlgebra.ι ℤ a := by
  have h := singularCohomologyPiExteriorPowerEquiv_ιMulti p n 1 ![a]
  rw [TopCat.singularCupMultilinear_one_apply, Matrix.cons_val_zero] at h
  rw [← h, LinearEquiv.symm_apply_apply]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- *The cup product on a torus is the exterior product*: under the equivalences
$`\bigwedge^j H^1(T^n; \mathbb{Z}) \simeq H^j(T^n; \mathbb{Z})`, the cup product $`a \smile b` of
$`a \in H^q(T^n; \mathbb{Z})` and $`b \in H^r(T^n; \mathbb{Z})` corresponds to the product, in the
exterior algebra on $`H^1(T^n; \mathbb{Z})`, of the elements corresponding to {lean}`a` and
{lean}`b`. Here $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`. -/
@[simp]
theorem coe_singularCohomologyPiExteriorPowerEquiv_symm_singularCup (n : ℕ) {q r s : ℕ}
    (h : q + r = s)
    (a : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) q)
    (b : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) r) :
    ((singularCohomologyPiExteriorPowerEquiv p n s).symm
        ((TopCat.of (Fin n → AddCircle p)).singularCup ℤ (λ_ _).inv (λ_ _).hom q r s h a b) :
        ExteriorAlgebra ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology
          (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1)) =
      ↑((singularCohomologyPiExteriorPowerEquiv p n q).symm a) *
        ↑((singularCohomologyPiExteriorPowerEquiv p n r).symm b) := by
  obtain ⟨x, rfl⟩ := (singularCohomologyPiExteriorPowerEquiv p n q).surjective a
  obtain ⟨y, rfl⟩ := (singularCohomologyPiExteriorPowerEquiv p n r).surjective b
  subst h
  have key := TopCat.singularCupExteriorPower_wedge (singularCup_self_pi p n) x y
  simp only [← coe_singularCohomologyPiExteriorPowerEquiv] at key
  rw [← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, exteriorPower.coe_wedge]

end ExteriorPower

/-- *A self-map of a torus acts on top cohomology by its determinant on $`H^1`.* For every
continuous map {lean}`g` of the torus $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}` to
itself, the pullback $`g^*` is multiplication on $`H^n(T^n; \mathbb{Z})` by the determinant of
$`g^*` on $`H^1(T^n; \mathbb{Z})`. -/
theorem singularCohomologyMap_pi_eq_det_smul {n : ℕ}
    (g : TopCat.of (Fin n → AddCircle p) ⟶ TopCat.of (Fin n → AddCircle p))
    (x : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n) :
    TopCat.singularCohomologyMap g n x =
      LinearMap.det (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) g 1).hom • x :=
  -- The general statement is for the `Module ℤ` action of the cohomology object, which agrees
  -- with the `AddCommGroup` `zsmul` of the statement by `int_smul_eq_zsmul`.
  (TopCat.singularCohomologyMap_eq_det_smul_of_surjective (singularCup_self_pi p n)
    ((nonempty_basis_singularCohomology_pi p n 1).some.reindex
      (finCongr (Nat.choose_one_right n)))
    (surjective_singularCupExteriorPower_pi p n n) g x).trans (int_smul_eq_zsmul _ _ _)

end AddCircle
