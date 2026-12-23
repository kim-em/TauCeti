/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Card
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeroth cohomology of the twisting sheaves on projective space

Let $`M` be a free $`R`-module with a basis $`b` indexed by a type $`\kappa`, and let
$`A = \operatorname{Sym} M \cong R[X_i | i \in \kappa]`, so that $`\operatorname{Proj} A` is
projective space over $`R`. This file computes the zeroth cohomology of the twisting sheaves
$`\mathcal{O}(n)` on $`\operatorname{Proj} A` as an $`R`-module, over any commutative ring $`R`.
When $`\kappa` has at least two elements:

* for $`j : \mathbb{N}`, $`H^0(\operatorname{Proj} A, \mathcal{O}(j)) \cong A_j`, the forms of
  degree $`j`, which is free with the basis of monomials of degree $`j` in the coordinates, indexed
  by the degree-$`j` multisets of $`\kappa`;
* for $`n < 0`, $`H^0(\operatorname{Proj} A, \mathcal{O}(n)) = 0`.

So $`H^0(\operatorname{Proj} A, \mathcal{O}(n))` is a free $`R`-module for every $`n : \mathbb{Z}`,
finitely generated when $`\kappa` is finite, of rank
$`\operatorname{multichoose}(\operatorname{card}(\kappa), j)` for $`n = j \ge 0`. On the projective
line this is the rank {forward_lean}`max (n + 1) 0`. This is the $`H^0` part of Hartshorne, Theorem
III.5.1, and follows from the computation of global sections
({name}`TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top`) through the identification of
zeroth cohomology with global sections.

Projective space of dimension zero, $`M` free of rank one, is the exception to the vanishing for
$`n < 0`: the coordinate is invertible there, so every twisting sheaf has a nonzero global section;
in particular $`H^0(\mathbb{P}^0_R, \mathcal{O}(-1)) \ne 0`.

## Main definitions

* {forward}`TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafLinearEquiv`:
  $`H^0(\operatorname{Proj} A, \mathcal{O}(j)) \simeq_{R} A_j`, an $`R`-linear isomorphism,.
* {forward}`TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafBasis`: the basis of
  $`H^0(\operatorname{Proj} A, \mathcal{O}(j))` given by the monomials of degree $`j`.

## Main results

* {forward}`TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg`:
  $`H^0(\operatorname{Proj} A, \mathcal{O}(n)) = 0` for $`n < 0`.
* {forward}`TauCeti.SymmetricAlgebra.free_cohomology_zero_twistingSheaf`,
  {forward}`TauCeti.SymmetricAlgebra.finite_cohomology_zero_twistingSheaf`:
  $`H^0(\operatorname{Proj} A, \mathcal{O}(n))` is free for every $`n`, and finitely generated when
  $`\kappa` is finite.
* {forward}`TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf`: its rank is
  $`\operatorname{multichoose}(\operatorname{card}(\kappa), j)` in degree $`j : \mathbb{N}`.
* {forward}`TauCeti.SymmetricAlgebra.nontrivial_cohomology_zero_twistingSheaf_of_unique`: on
  projective space of dimension zero over a nonzero ring,
  $`H^0(\operatorname{Proj} A, \mathcal{O}(m)) \ne 0` for every $`m : \mathbb{Z}`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.finrank_cohomology_zero_twistingSheaf`: on the
  projective line, $`H^0(\mathbb{P}^1_R, \mathcal{O}(n))` is free of rank
  {forward_lean}`max (n + 1) 0` for every $`n : \mathbb{Z}`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem III.5.1(a).
* [Stacks, Lemma 30.8.1 (01XS)](https://stacks.math.columbia.edu/tag/01XS)
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SymmetricAlgebra

universe u

variable {R : Type u} {M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*}

local notation "𝒜" => homogeneousSubmodule R M

/-- *The zeroth cohomology of $`\mathcal{O}(j)` on projective space is the module of forms of degree
{lean}`j`*: $`H^0(\operatorname{Proj} A, \mathcal{O}(j)) \simeq_{R} A_j`, an $`R`-linear
isomorphism, for $`A = \operatorname{Sym} M` and {lean}`M` free of rank at least two. The inverse
sends a form $`r` to the class of the global section $`r / 1`. -/
def cohomologyZeroTwistingSheafLinearEquiv (j : ℕ) (b : Module.Basis κ R M) [Nontrivial κ] :
    Cohomology (Proj.twistingSheaf 𝒜 j) 0 ≃ₗ[R] 𝒜 j :=
  (cohomologyZeroBaseLinearEquiv R _ _).trans
    (homogeneousSubmoduleLinearEquivTwistingSheafTop j b).symm

@[simp]
theorem cohomologyZeroTwistingSheafLinearEquiv_symm_apply (j : ℕ) (b : Module.Basis κ R M)
    [Nontrivial κ] (r : 𝒜 j) :
    (cohomologyZeroTwistingSheafLinearEquiv j b).symm r =
      (cohomologyZeroBaseLinearEquiv R _ _).symm
        (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ r) := by
  rw [cohomologyZeroTwistingSheafLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, homogeneousSubmoduleLinearEquivTwistingSheafTop_apply]

/-- The basis of $`H^0(\operatorname{Proj} A, \mathcal{O}(j))` given by the monomials of degree
{lean}`j` in the coordinates, indexed by the degree-{lean}`j` multisets of basis indices. -/
def cohomologyZeroTwistingSheafBasis (j : ℕ) (b : Module.Basis κ R M) [Nontrivial κ] :
    Module.Basis (Sym κ j) R (Cohomology (Proj.twistingSheaf 𝒜 j) 0) :=
  (b.symmetricAlgebraHomogeneous j).map (cohomologyZeroTwistingSheafLinearEquiv j b).symm

/-- The monomial basis vector of $`H^0(\operatorname{Proj} A, \mathcal{O}(j))` indexed by {lean}`s`
corresponds to the monomial $`\prod_{i \in s} X_i`. -/
@[simp]
theorem cohomologyZeroTwistingSheafLinearEquiv_basis (j : ℕ) (b : Module.Basis κ R M)
    [Nontrivial κ] (s : Sym κ j) :
    cohomologyZeroTwistingSheafLinearEquiv j b (cohomologyZeroTwistingSheafBasis j b s) =
      b.symmetricAlgebraHomogeneous j s := by
  rw [cohomologyZeroTwistingSheafBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- *Twisting sheaves of negative degree have no zeroth cohomology* on projective space:
$`H^0(\operatorname{Proj} A, \mathcal{O}(n)) = 0` for $`n < 0`, with $`A = \operatorname{Sym} M` and
{lean}`M` free of rank at least two. -/
theorem subsingleton_cohomology_zero_twistingSheaf_of_neg {n : ℤ} (hn : n < 0)
    (b : Module.Basis κ R M) [Nontrivial κ] :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  have : Subsingleton Γ(Proj.twistingSheaf 𝒜 n, ⊤) :=
    ⟨fun s t ↦ (twistingSheaf_top_eq_zero_of_neg hn b s).trans
      (twistingSheaf_top_eq_zero_of_neg hn b t).symm⟩
  (cohomologyZeroBaseLinearEquiv R _ _).toEquiv.subsingleton

/-- The zeroth cohomology $`H^0(\operatorname{Proj} A, \mathcal{O}(n))` on projective space is a
free {lean}`R`-module for every $`n : \mathbb{Z}`. -/
theorem free_cohomology_zero_twistingSheaf (n : ℤ) (b : Module.Basis κ R M) [Nontrivial κ] :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) := by
  rcases lt_or_ge n 0 with hn | hn
  · have := subsingleton_cohomology_zero_twistingSheaf_of_neg (R := R) hn b
    exact .of_subsingleton _ _
  · lift n to ℕ using hn
    exact .of_basis (cohomologyZeroTwistingSheafBasis n b)

/-- The zeroth cohomology $`H^0(\operatorname{Proj} A, \mathcal{O}(n))` on projective space of
finite dimension is a finitely generated {lean}`R`-module for every $`n : \mathbb{Z}`. -/
theorem finite_cohomology_zero_twistingSheaf (n : ℤ) (b : Module.Basis κ R M) [Nontrivial κ]
    [Finite κ] : Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) := by
  rcases lt_or_ge n 0 with hn | hn
  · have := subsingleton_cohomology_zero_twistingSheaf_of_neg (R := R) hn b
    infer_instance
  · lift n to ℕ using hn
    exact .of_basis (cohomologyZeroTwistingSheafBasis n b)

/-- *The rank of $`H^0(\operatorname{Proj} A, \mathcal{O}(j))`* on projective space with homogeneous
coordinates indexed by {lean}`κ` is the number
$`\operatorname{multichoose}(\operatorname{card}(\kappa), j)` of monomials of degree {lean}`j`. -/
theorem finrank_cohomology_zero_twistingSheaf [Nontrivial R] (j : ℕ) (b : Module.Basis κ R M)
    [Nontrivial κ] [Fintype κ] :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 j) 0) = (Fintype.card κ).multichoose j := by
  classical
  rw [Module.finrank_eq_card_basis (cohomologyZeroTwistingSheafBasis j b),
    Sym.card_sym_eq_multichoose]

/-- *Twisting sheaves on projective space of dimension zero have nonzero sections.* For {lean}`M`
free of rank one over a nonzero ring {lean}`R`,
$`H^0(\operatorname{Proj}(\operatorname{Sym} M), \mathcal{O}(m))` is nontrivial for every
$`m : \mathbb{Z}`. In particular $`H^0(\mathbb{P}^0_R, \mathcal{O}(-1)) \ne 0`. -/
theorem nontrivial_cohomology_zero_twistingSheaf_of_unique [Nontrivial R] [Unique κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 m) 0) := by
  set x := _root_.SymmetricAlgebra.ι R M (b default)
  have hx : x ∈ 𝒜 1 := ι_mem_homogeneousSubmodule R M _
  -- The coordinate `x` does not vanish anywhere on `Proj (Sym M) = D₊(x)`, so `xᵐ = xʲ / xᵏ`
  -- with `j = k + m` is a global section; it is nonzero since `x` is a nonzerodivisor.
  obtain ⟨k, j, hkj⟩ : ∃ k j : ℕ, (j : ℤ) = k + m := ⟨m.natAbs, (m.natAbs + m).toNat, by omega⟩
  have hxk : x ^ k ∈ 𝒜 k := by simpa using SetLike.pow_mem_graded k hx
  have hxj : x ^ j ∈ 𝒜 j := by simpa using SetLike.pow_mem_graded j hx
  have hspan : Submodule.span R {b default} = ⊤ := by simpa [Set.range_unique] using b.span_eq
  let s := Proj.twistingSheaf.const hkj (x ^ j) (x ^ k) hxj hxk ⊤
    ((basicOpen_ι_eq_top R M hspan).ge.trans (Proj.le_basicOpen_pow 𝒜 x k))
  have hs : s ≠ 0 := by
    intro h0
    have h := congrArg ((Proj.twistingSheaf 𝒜 m).presheaf.map
      (homOfLE (le_top : Proj.basicOpen 𝒜 x ≤ ⊤)).op) h0
    rw [map_zero, Proj.twistingSheaf.res_const, Proj.twistingSheaf.const_eq_zero_iff
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hx)] at h
    obtain ⟨N, hN⟩ := h
    rw [← pow_add] at hN
    exact ((_root_.SymmetricAlgebra.isRegular_ι_basis b default).pow (N + j)).ne_zero hN
  have : Nontrivial Γ(Proj.twistingSheaf 𝒜 m, ⊤) := nontrivial_of_ne s 0 hs
  exact (cohomologyZeroBaseLinearEquiv R _ _).toEquiv.nontrivial

end TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- $`H^0(\mathbb{P}^1_R, \mathcal{O}(n))` is a free {lean}`R`-module for every $`n : \mathbb{Z}`.
-/
instance free_cohomology_zero_twistingSheaf (n : ℤ) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  SymmetricAlgebra.free_cohomology_zero_twistingSheaf n (Pi.basisFun R (Fin 2))

/-- $`H^0(\mathbb{P}^1_R, \mathcal{O}(n))` is a finitely generated {lean}`R`-module for every
$`n : \mathbb{Z}`, over any ring. -/
instance finite_cohomology_zero_twistingSheaf (n : ℤ) :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) :=
  SymmetricAlgebra.finite_cohomology_zero_twistingSheaf n (Pi.basisFun R (Fin 2))

/-- *The zeroth cohomology of $`\mathcal{O}(n)` on the projective line* has rank
{lean}`max (n + 1) 0`: the free {lean}`R`-module $`H^0(\mathbb{P}^1_R, \mathcal{O}(n))` has rank
$`n + 1` for $`n \ge 0`, and vanishes for $`n < 0`. -/
theorem finrank_cohomology_zero_twistingSheaf [Nontrivial R] (n : ℤ) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) = (n + 1).toNat := by
  rcases lt_or_ge n 0 with hn | hn
  · have := SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (R := R) hn
      (Pi.basisFun R (Fin 2))
    rw [Module.finrank_zero_of_subsingleton]
    omega
  · lift n to ℕ using hn
    rw [SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf n (Pi.basisFun R (Fin 2)),
      Fintype.card_fin, Nat.multichoose_two]
    omega

end TauCeti.AlgebraicGeometry.projectiveLine
