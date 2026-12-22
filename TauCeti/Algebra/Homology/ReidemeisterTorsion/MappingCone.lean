/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Homology
public import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
public import TauCeti.Algebra.Homology.ModuleCat.Shift.Basic
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.LinearAlgebra.Alternating.Append
import TauCeti.LinearAlgebra.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion of shifted complexes and of mapping cones

The torsion of based chain complexes over a field is not invariant under quasi-isomorphisms, nor
even under chain homotopy equivalences, of based complexes: it changes by the torsion of the
mapping cone. This file proves this transformation law.

Let $`C` be a based chain complex and let $`D` be $`C` shifted up by one degree with negated
differentials: isomorphisms $`e(i) : D_{i+1} \simeq C_i` turn the differential of $`D` into the
negative of that of $`C`, and carry the basis of $`D_{i+1}` to that of $`C_i`. Then $`D` is
acyclic exactly when $`C` is ({name}`HomologicalComplex.acyclic_iff_of_shift`, from
{module}`TauCeti.Algebra.Homology.ModuleCat.Shift.Basic`), and
$`\tau(D) = \varepsilon \cdot \tau(C)^{-1}` with $`\varepsilon = \prod_j (-1)^{\dim B_j}`, where
$`B_j \subseteq C_j` is the space of boundaries
({forward}`HomologicalComplex.reidemeisterTorsion_eq_mul_inv_of_shift`). Indeed the brackets of $`D`
are those of $`C` in the previous degree, up to the sign coming from the negated lifts, and they
enter the torsion with the opposite exponents.

The mapping cone $`\operatorname{homotopyCofiber}(\varphi)` of a chain map
$`\varphi : K \longrightarrow L` has the term $`K_{i-1} \oplus L_i` in degree $`i`. Bases of $`K`
and $`L` give it the basis {name}`HomologicalComplex.homotopyCofiber.basis`, from
{module}`TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber`: the basis of $`L_i` followed by that
of $`K_{i-1}`. The cone sits in the degreewise split short exact sequence
$`L \longrightarrow \operatorname{cone}(\varphi) \longrightarrow \operatorname{cone}(K \longrightarrow 0)`,
whose last term is $`K` shifted up by one degree with negated differentials, and whose bases are
compatible. The multiplicativity of the torsion and the shift formula give, for $`K` acyclic,
$`\tau(\operatorname{cone}(\varphi)) = \varepsilon \cdot \tau(L) \cdot \tau(K)^{-1}` with the sign
$`\varepsilon = \prod_j (-1)^{\dim B(K)_j \cdot (\dim B(L)_j + 1)}`
({forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber`). For a quasi-isomorphism
$`\varphi` with $`K` bounded, this reads
$`\tau(L) = \varepsilon \cdot \tau(\operatorname{cone}(\varphi)) \cdot \tau(K)`
({forward}`HomologicalComplex.reidemeisterTorsion_eq_mul_of_quasiIso`); the cone of a
quasi-isomorphism is acyclic, so this compares the torsions of $`K` and $`L` through the torsion of
the cone, which is in general not $`\pm1`.

A complex $`C` that is not acyclic has torsion $`0`, but a choice of bases $`h(i)` of its homology
groups gives the torsion $`\tau(C, c, h)`
({name}`HomologicalComplex.reidemeisterTorsionWithHomology`), nonzero for a bounded complex. This is
the torsion of an acyclic mapping cone. Let $`G` be a complex with zero differential and bases
$`g(i)` of $`G_i`, and let $`\zeta : G \longrightarrow C` be a chain map carrying each $`g(i, k)` to
a cycle representing $`h(i, k)`; for instance $`G` may be the complex of homology groups of $`C`,
with $`g = h`. Every cycle of $`C` is then a boundary plus a value of $`\zeta`, and a value of
$`\zeta` is a boundary only if it is zero, so the mapping cone of $`\zeta` is acyclic. This holds
over any ring and needs no bases: the mapping cone of a chain map from a complex with zero
differential is acyclic as soon as the chain map induces bijections from the terms of that complex
onto the homology groups of its target
({name}`HomologicalComplex.acyclic_homotopyCofiber_of_bijective`, from
{module}`TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber`); here the bijections hold because
$`\zeta` carries the bases $`g(i)` to cycles representing the bases $`h(i)`
({name}`HomologicalComplex.moduleCatHomologyClass_bijective_of_basis`). The boundaries of the cone
of $`\zeta` in degree $`j` are the cycles $`Z_j` of $`C`, based by a basis of the boundaries $`B_j`
followed by the representatives $`\zeta(g(j))`, and these lift to the lifts of the basis of $`B_j`
followed by the basis $`g(j)`. So the brackets of the cone are exactly the brackets
$`[b_{j+1} z_{j+1} s_j / c_{j+1}]` of $`C` with its homology bases, and
$`\tau(\operatorname{cone}(\zeta)) = \tau(C, c, h)`, with no sign
({forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber_eq_reidemeisterTorsionWithHomology`).
The torsion of a complex with based homology is thereby the torsion of a based acyclic complex, to
which the formulas for acyclic complexes apply.

If $`\psi : K \longrightarrow L` is bijective in every degree, its mapping cone is acyclic
({name}`HomologicalComplex.homotopyCofiber.acyclic_of_quasiIso`) whether or not $`K` and $`L` are,
and its torsion is computed directly from its brackets. Writing a basis of $`L_j` as
$`\operatorname{cL}(j)`, the boundaries of the cone in degree $`j` have the basis
$`d(\operatorname{inlX}(\psi^{-1}(\operatorname{cL}(j))))`, with the lifts
$`\operatorname{inlX}(\psi^{-1}(\operatorname{cL}(j)))`. In degree $`j + 1` the boundary basis is
$`\operatorname{inrX}(\operatorname{cL}(j + 1))` plus vectors of $`\operatorname{inlX}(K_j)`, which
the lifts span, so the bracket is block triangular, with the determinant $`\det (\psi_j)^{-1}` of
$`\psi^{-1}(\operatorname{cL}(j))` in the basis $`\operatorname{cK}(j)` on its diagonal
({name}`AlternatingMap.map_append_add_of_mem_span`). Hence
$`\tau(\operatorname{cone}(\psi)) = \prod_j \det(\psi_j)^{-(-1)^j}`, with no sign
({forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber_of_forall_bijective`). For
instance the cone of $`1 - t \varphi`, for a chain endomorphism $`\varphi`, is the algebraic mapping
torus of $`\varphi` (see
{module -checked}`TauCeti.Algebra.Homology.ReidemeisterTorsion.MappingTorus`).

## Main declarations

* {forward}`HomologicalComplex.reidemeisterTorsion_eq_mul_inv_of_shift`: the torsion of a shifted
  complex is, up to sign, the inverse of the torsion of the original complex.
* {forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber`: the torsion of a mapping cone.
* {forward}`HomologicalComplex.reidemeisterTorsion_eq_mul_of_quasiIso`: the change of the torsion
  under a quasi-isomorphism of based complexes.
* {forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber_eq_reidemeisterTorsionWithHomology`:
  the torsion of the acyclic mapping cone of a chain map carrying bases to cycles representing
  homology bases is the torsion of the complex with these homology bases.
* {forward}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber_of_forall_bijective`: the torsion
  of the mapping cone of a chain map bijective in every degree.

## References

* J. Milnor, _Whitehead torsion_, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, _Introduction to combinatorial torsions_, Birkhäuser 2001, §1 and §3.
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F]

section Shift

variable {C D : ChainComplex (ModuleCat F) ℤ} (e : ∀ i, D.X (i + 1) ≃ₗ[F] C.X i)
  (he : ∀ i x, e i ((D.d (i + 1 + 1) (i + 1)).hom x) = -(C.d (i + 1) i).hom (e (i + 1) x))

variable {n m : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))
  (d : ∀ i, Basis (Fin (m i)) F (D.X i)) (hm : ∀ i, m (i + 1) = n i)
  (hd : ∀ i k, e i (d (i + 1) k) = c i (Fin.cast (hm i) k))

include he hd in
/-- The bracket of {lean}`C` in degree $`j + 1`, computed with the images under {lean}`e` of
boundary bases of {lean}`D` and with the negated images of lifts in {lean}`D`, is $`(-1)^q` times
the bracket of {lean}`D` in degree $`j + 2`, where {lean}`q` is the dimension of the boundaries of
{lean}`D` in degree $`j + 1`. -/
private theorem torsionBracket_of_shift {j : ℤ} (h : D.ExactAt (j + 1 + 1))
    (h' : C.ExactAt (j + 1)) {p q : ℕ}
    (b₁ : Basis (Fin p) F (LinearMap.range (D.d (j + 1 + 1 + 1) (j + 1 + 1)).hom))
    (b₀ : Basis (Fin q) F (LinearMap.range (D.d (j + 1 + 1) (j + 1)).hom))
    (s : Fin q → D.X (j + 1 + 1)) (hs : ∀ k, (D.d (j + 1 + 1) (j + 1)).hom (s k) = b₀ k)
    (hs' : ∀ k, (C.d (j + 1) j).hom (-e (j + 1) (s k)) =
      b₀.map (boundaryEquivOfShift e he j) k) :
    torsionBracket c (by simp) (by simp) h' (b₁.map (boundaryEquivOfShift e he (j + 1)))
        (b₀.map (boundaryEquivOfShift e he j)) (fun k ↦ -e (j + 1) (s k)) hs' =
      (-1) ^ q * torsionBracket d (by simp) (by simp) h b₁ b₀ s hs :=
  torsionBracket_eq_pow_mul d _ _ h b₁ b₀ s hs _ _ h' _ _ _ hs' (e (j + 1)) (hm (j + 1)).symm
    (fun k ↦ by simp [hd]) (fun k ↦ by simp) (-1) fun k ↦ by simp

include he hd in
/-- *The torsion of a shifted complex.* Let {lean}`D` be the complex {lean}`C` shifted up by one
degree with negated differentials: there are isomorphisms $`e(i) : D_{i+1} \simeq C_i` under which
the differential of {lean}`D` becomes the negative of that of {lean}`C`, and $`e(i)` sends the basis
$`d(i + 1)` of $`D_{i+1}` to the basis $`c(i)` of $`C_i`. Then
$`\tau(D) = \varepsilon \cdot \tau(C)^{-1}`, where $`\varepsilon = \prod_j (-1)^{\dim B_j}` and
$`B_j \subseteq C_j` is the space of boundaries of {lean}`C` in degree $`j`. This holds for every
complex, both sides being $`0` when {lean}`C` is not acyclic or is unbounded. -/
theorem reidemeisterTorsion_eq_mul_inv_of_shift :
    D.reidemeisterTorsion d =
      (∏ᶠ j : ℤ, (-1 : F) ^ finrank F (LinearMap.range (C.d (j + 1) j).hom)) *
        (C.reidemeisterTorsion c)⁻¹ := by
  -- A shifted complex is bounded exactly when the original one is.
  have hfin : {i | m i ≠ 0}.Finite ↔ {i | n i ≠ 0}.Finite := by
    have himage : {i | m i ≠ 0} = (· + 1) '' {i | n i ≠ 0} := by
      ext i
      refine ⟨fun hi ↦ ⟨i - 1, ?_, by simp⟩, ?_⟩
      · have := hm (i - 1)
        rw [sub_add_cancel] at this
        simpa [← this] using hi
      · rintro ⟨j, hj, rfl⟩
        simpa [hm] using hj
    rw [himage, Set.finite_image_iff (add_left_injective (1 : ℤ)).injOn]
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · simp [reidemeisterTorsion_of_not_finite _ _ hn,
      reidemeisterTorsion_of_not_finite _ _ (mt hfin.1 hn)]
  by_cases hC : C.Acyclic
  swap
  · simp [reidemeisterTorsion_of_not_acyclic _ _ hC,
      reidemeisterTorsion_of_not_acyclic _ _ (mt (acyclic_iff_of_shift e he).1 hC)]
  have hD := (acyclic_iff_of_shift e he).2 hC
  have : ∀ i, Module.Finite F (D.X i) := fun i ↦ .of_basis (d i)
  -- Compute the torsion of `D` with arbitrary boundary bases `b'` and lifts `s'`, and that of `C`
  -- with their images `b` under `e` and the negated images `s` of the lifts.
  let b' (j : ℤ) := finBasis F (LinearMap.range (D.d (j + 1) j).hom)
  let s' (j : ℤ) (k : Fin (finrank F (LinearMap.range (D.d (j + 1) j).hom))) : D.X (j + 1) :=
    Function.surjInv (D.d (j + 1) j).hom.surjective_rangeRestrict (b' j k)
  have hs' (j : ℤ) (k) : (D.d (j + 1) j).hom (s' j k) = b' j k :=
    congrArg Subtype.val (Function.surjInv_eq (D.d (j + 1) j).hom.surjective_rangeRestrict _)
  let b (j : ℤ) := (b' (j + 1)).map (boundaryEquivOfShift e he j)
  have hs (j : ℤ) (k) : (C.d (j + 1) j).hom (-e (j + 1) (s' (j + 1) k)) = b j k := by
    simp [b, ← he, hs']
  have hq (j : ℤ) : finrank F (LinearMap.range (D.d (j + 1 + 1) (j + 1)).hom) =
      finrank F (LinearMap.range (C.d (j + 1) j).hom) :=
    (boundaryEquivOfShift e he j).finrank_eq
  have hε : Function.HasFiniteMulSupport fun j : ℤ ↦
      (-1 : F) ^ finrank F (LinearMap.range (C.d (j + 1) j).hom) := by
    simpa using hasFiniteMulSupport_neg_one_pow_finrank_mul C c hn fun _ ↦ 1
  have hτ : Function.HasFiniteMulSupport fun j : ℤ ↦
      (torsionBracket c (by simp) (by simp) (hC (j + 1)) (b (j + 1)) (b j) _ (hs j) ^
        (j.negOnePow : ℤ))⁻¹ :=
    (hn.preimage (add_left_injective (1 : ℤ)).injOn).subset <|
      Function.mulSupport_subset_iff'.2 fun j hj ↦ by
        rw [torsionBracket_eq_one c _ _ _ _ _ _ _ (by simpa using hj), one_zpow, inv_one]
  rw [reidemeisterTorsion_eq_finprod (hfin.2 hn) hD b' s' hs',
    reidemeisterTorsion_eq_finprod hn hC b _ hs, ← finprod_inv_distrib,
    ← finprod_mul_distrib hε hτ, ← finprod_comp_equiv (Equiv.addRight (1 : ℤ))]
  refine finprod_congr fun j ↦ ?_
  -- The bracket of `D` in degree `j + 2` is `±` the bracket of `C` in degree `j + 1`, and enters
  -- the torsion with the opposite exponent.
  have hβ := torsionBracket_of_shift e he c d hm hd (hD (j + 1 + 1)) (hC (j + 1)) (b' (j + 1 + 1))
    (b' (j + 1)) (s' (j + 1)) (hs' (j + 1)) (hs j)
  rw [Equiv.coe_addRight, hβ, ← hq j]
  rcases Int.units_eq_one_or j.negOnePow with hj | hj
  · simp [Int.negOnePow_succ, hj]
    field_simp
  · simp [Int.negOnePow_succ, hj, ← mul_assoc, ← mul_pow]

end Shift

section MappingCone

open Limits ZeroObject

open homotopyCofiber in
/-- *The torsion of a mapping cone.* Let $`\varphi : K \longrightarrow L` be a chain map of based
complexes with {lean}`K` acyclic, and give its mapping cone {lean}`homotopyCofiber φ`, whose term in
degree $`i` is $`K_{i-1} \oplus L_i`, the basis {name}`homotopyCofiber.basis` made of the basis of
$`L_i` followed by that of $`K_{i-1}`. Then
$`\tau(\operatorname{cone}(\varphi)) = \varepsilon \cdot \tau(L) \cdot \tau(K)^{-1}`, with the sign
$`\varepsilon = \prod_j (-1)^{\dim B(K)_j \cdot (\dim B(L)_j + 1)}` given by the dimensions of the
boundaries $`B(K)_j \subseteq K_j` and $`B(L)_j \subseteq L_j`. When {lean}`L` is not acyclic,
neither is the cone, and both sides are $`0`. -/
theorem reidemeisterTorsion_homotopyCofiber {K L : ChainComplex (ModuleCat F) ℤ} (φ : K ⟶ L)
    {nK nL : ℤ → ℕ} (cK : ∀ i, Basis (Fin (nK i)) F (K.X i))
    (cL : ∀ i, Basis (Fin (nL i)) F (L.X i)) (hK : K.Acyclic) :
    (homotopyCofiber φ).reidemeisterTorsion (basis φ cK cL) =
      (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (K.d (j + 1) j).hom) *
        (finrank F (LinearMap.range (L.d (j + 1) j).hom) + 1))) *
      (L.reidemeisterTorsion cL * (K.reidemeisterTorsion cK)⁻¹) := by
  have hc : ∀ j, ∃ i, (ComplexShape.down ℤ).Rel i j := fun j ↦ ⟨j + 1, by simp⟩
  -- The mapping cone of `K ⟶ 0` is `K` shifted up by one degree, with negated differentials.
  let e (i : ℤ) : (homotopyCofiber (0 : K ⟶ 0)).X (i + 1) ≃ₗ[F] K.X i :=
    zeroEquiv K (by simp : (ComplexShape.down ℤ).Rel (i + 1) i)
  have he (i : ℤ) := zeroEquiv_d K (i := i + 1 + 1) (j := i + 1) (k := i) (by simp) (by simp)
  have hm (i : ℤ) : nK (i + 1 - 1) = nK i := by simp
  have hshift := reidemeisterTorsion_eq_mul_inv_of_shift e he cK (zeroBasis cK) hm
    (zeroEquiv_zeroBasis cK)
  have hq (j : ℤ) : finrank F (LinearMap.range
      ((homotopyCofiber (0 : K ⟶ 0)).d (j + 1 + 1) (j + 1)).hom) =
      finrank F (LinearMap.range (K.d (j + 1) j).hom) :=
    (boundaryEquivOfShift e he j).finrank_eq
  have hS := coneShortComplex_shortExact φ hc
  have h₃ := (acyclic_iff_of_shift e he).2 hK
  by_cases hL : L.Acyclic
  swap
  · -- If the cone were acyclic, its projection to the acyclic cone of `K ⟶ 0` would be a
    -- quasi-isomorphism, and its kernel `L` would be acyclic.
    have hcone : ¬(homotopyCofiber φ).Acyclic := fun h ↦
      hL (hS.acyclic_X₁ ((quasiIso_iff _).2 fun i ↦ (quasiIsoAt_iff_exactAt _ i (h i)).2 (h₃ i)))
    simp [reidemeisterTorsion_of_not_acyclic _ _ hL, reidemeisterTorsion_of_not_acyclic _ _ hcone]
  -- The multiplicativity of the torsion in `L ⟶ cone φ ⟶ cone (K ⟶ 0)`.
  have hmul := reidemeisterTorsion_eq_mul_of_shortExact hS hL h₃ cL (zeroBasis cK) (basis φ cK cL)
    (fun i k ↦ basis_castAdd φ cK cL i k) (fun i k ↦ by
      rw [basis_natAdd, zeroBasis_apply]
      have h₀ := inlX_mapArrowHom_f φ (0 : K ⟶ 0) hc (Arrow.homMk (𝟙 K) 0) (i - 1) i (by simp)
      have h := congr(($h₀).hom (cK (i - 1) k))
      simp only [Arrow.homMk_left, id_f] at h
      exact h)
  rw [hmul, hshift]
  simp only [hq]
  by_cases hn : {i | nK i ≠ 0}.Finite
  swap
  · simp [reidemeisterTorsion_of_not_finite _ _ hn]
  -- Combine the Koszul sign of the multiplicativity formula with the sign of the shift.
  have hε := finprod_mul_distrib
    (hasFiniteMulSupport_neg_one_pow_finrank_mul K cK hn fun j ↦
      finrank F (LinearMap.range (L.d (j + 1) j).hom))
    (hasFiniteMulSupport_neg_one_pow_finrank_mul K cK hn fun _ ↦ 1)
  simp only [mul_one, ← pow_add, ← mul_add_one] at hε
  rw [hε]
  ring

open homotopyCofiber in
/-- *The torsion under a quasi-isomorphism.* The torsion of based complexes is not invariant under
quasi-isomorphisms, nor even under chain homotopy equivalences; it changes by the torsion of the
mapping cone. If $`\varphi : K \longrightarrow L` is a quasi-isomorphism of based complexes with
{lean}`K` bounded, then
$`\tau(L) = \varepsilon \cdot \tau(\operatorname{cone}(\varphi)) \cdot \tau(K)`, where the mapping
cone has the basis {name}`homotopyCofiber.basis` and
$`\varepsilon = \prod_j (-1)^{\dim B(K)_j \cdot (\dim B(L)_j + 1)}` is the sign of
{name}`HomologicalComplex.reidemeisterTorsion_homotopyCofiber`. When {lean}`K` is not acyclic,
neither is {lean}`L`, and both sides are $`0`. -/
theorem reidemeisterTorsion_eq_mul_of_quasiIso {K L : ChainComplex (ModuleCat F) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] {nK nL : ℤ → ℕ} (cK : ∀ i, Basis (Fin (nK i)) F (K.X i))
    (cL : ∀ i, Basis (Fin (nL i)) F (L.X i)) (hn : {i | nK i ≠ 0}.Finite) :
    L.reidemeisterTorsion cL =
      (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (K.d (j + 1) j).hom) *
        (finrank F (LinearMap.range (L.d (j + 1) j).hom) + 1))) *
      ((homotopyCofiber φ).reidemeisterTorsion (basis φ cK cL) * K.reidemeisterTorsion cK) := by
  have hKL : K.Acyclic ↔ L.Acyclic := forall_congr' fun i ↦ exactAt_iff_of_quasiIsoAt φ i
  by_cases hK : K.Acyclic
  swap
  · simp [reidemeisterTorsion_of_not_acyclic _ _ hK,
      reidemeisterTorsion_of_not_acyclic _ _ (mt hKL.2 hK)]
  -- The sign squares to `1`, and `τ(K)` is nonzero.
  have hsupp := hasFiniteMulSupport_neg_one_pow_finrank_mul K cK hn fun j ↦
    finrank F (LinearMap.range (L.d (j + 1) j).hom) + 1
  have hε : (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (K.d (j + 1) j).hom) *
      (finrank F (LinearMap.range (L.d (j + 1) j).hom) + 1))) *
      (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (K.d (j + 1) j).hom) *
        (finrank F (LinearMap.range (L.d (j + 1) j).hom) + 1))) = 1 := by
    rw [← finprod_mul_distrib hsupp hsupp]
    simp [← mul_pow]
  rw [reidemeisterTorsion_homotopyCofiber φ cK cL hK]
  simp [← mul_assoc, hε, reidemeisterTorsion_ne_zero K cK hn hK]

end MappingCone

section HomologySection

open homotopyCofiber

variable {C G : ChainComplex (ModuleCat F) ℤ} (ζ : G ⟶ C) (hG : ∀ i j, G.d i j = 0)
  {m : ℤ → ℕ} (g : ∀ i, Basis (Fin (m i)) F (G.X i))
  (h : ∀ i, Basis (Fin (m i)) F (C.homology i))
  (y : ∀ i, Fin (m i) → C.cycles i) (hy : ∀ i k, C.homologyπ i (y i k) = h i k)
  (hζ : ∀ i k, C.iCycles i (y i k) = ζ.f i (g i k))

/-- The basis of the boundaries of the mapping cone in degree {lean}`j`: a basis of the boundaries
$`B_j` of {lean}`C` followed by the cycles representing the homology basis {lean}`h j`, included
into the cone. -/
private def coneBoundaryBasis {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (j : ℤ) :
    Basis (Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom) + m j)) F
      (LinearMap.range ((homotopyCofiber ζ).d (j + 1) j).hom) :=
  ((kerBasisOfHomology (ChainComplex.prev ℤ j) (ChainComplex.next ℤ j)
    (chosenBoundaryBasis C c (j + 1) j) (h j) (y j) (hy j)).map
      ((LinearEquiv.ofInjective ((inrX ζ j).hom ∘ₗ (LinearMap.ker (C.d j (j - 1)).hom).subtype)
        ((inrX_hom_injective ζ j).comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (range_inrX_comp_subtype ζ hG
          fun i ↦ moduleCatHomologyClass_bijective_of_basis C _ _ _ (g i) (h i) (y i) (hy i)
            (hζ i))))).reindex
    finSumFinEquiv

private theorem coe_coneBoundaryBasis {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (j : ℤ)
    (k : Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom) + m j)) :
    (coneBoundaryBasis ζ hG g h y hy hζ c j k : (homotopyCofiber ζ).X j) =
      (inrX ζ j).hom (Fin.append (fun k ↦ (chosenBoundaryBasis C c (j + 1) j k : C.X j))
        (fun k ↦ C.iCycles j (y j k)) k) := by
  induction k using Fin.addCases <;> simp [coneBoundaryBasis]

/-- Lifts to the mapping cone of the basis {name}`coneBoundaryBasis` of its boundaries. -/
private def coneLift {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (j : ℤ) :
    Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom) + m j) → (homotopyCofiber ζ).X (j + 1) :=
  Fin.append (fun k ↦ (inrX ζ (j + 1)).hom (chosenBoundaryLift C c (j + 1) j k))
    fun k ↦ (inlX ζ j (j + 1) (by simp)).hom (g j k)

private theorem coneLift_spec {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (j : ℤ) (k) :
    ((homotopyCofiber ζ).d (j + 1) j).hom (coneLift ζ g c j k) =
      coneBoundaryBasis ζ hG g h y hy hζ c j k := by
  rw [coe_coneBoundaryBasis, homotopyCofiber_d]
  induction k using Fin.addCases with
  | left k => simp [coneLift, chosenBoundaryLift_spec]
  | right k => simp [coneLift, inlX_d_apply_of_d_eq_zero ζ _ (hG _ _), hζ]

/-- Including the basis of {lean}`G.X a` into the mapping cone along $`a = j`; the degrees {lean}`j`
and $`j + 1 - 1` are only propositionally equal. -/
private theorem inlX_hom_cast {j a : ℤ} (ha : a = j) (k : Fin (m a))
    (h₁ : (ComplexShape.down ℤ).Rel (j + 1) a) (h₂ : (ComplexShape.down ℤ).Rel (j + 1) j) :
    (inlX ζ j (j + 1) h₂).hom (g j (Fin.cast (by rw [ha]) k)) =
      (inlX ζ a (j + 1) h₁).hom (g a k) := by
  subst ha
  rfl

include hG hy hζ in
/-- The brackets of the mapping cone are the brackets of {lean}`C` with its homology bases. -/
private theorem torsionBracket_coneBoundaryBasis {n : ℤ → ℕ}
    (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (j : ℤ) (hj : (homotopyCofiber ζ).ExactAt (j + 1)) :
    torsionBracket (basis ζ g c) (by simp) (by simp) hj
        (coneBoundaryBasis ζ hG g h y hy hζ c (j + 1)) (coneBoundaryBasis ζ hG g h y hy hζ c j)
        (coneLift ζ g c j) (coneLift_spec ζ hG g h y hy hζ c j) =
      torsionBracketWithHomology c (by simp) (by simp)
        (chosenBoundaryBasis C c (j + 1 + 1) (j + 1)) (h (j + 1))
        (y (j + 1)) (hy (j + 1)) (chosenBoundaryBasis C c (j + 1) j)
        (chosenBoundaryLift C c (j + 1) j) (chosenBoundaryLift_spec C c (j + 1) j) := by
  have hn₁ := eq_add_of_exactAt (basis ζ g c) (by simp) (by simp) hj
    (coneBoundaryBasis ζ hG g h y hy hζ c (j + 1)) (coneBoundaryBasis ζ hG g h y hy hζ c j)
  have hm : m (j + 1 - 1) = m j := by rw [add_sub_cancel_right]
  have hn₂ : n (j + 1) = finrank F (LinearMap.range (C.d (j + 1 + 1) (j + 1)).hom) + m (j + 1) +
      finrank F (LinearMap.range (C.d (j + 1) j).hom) := by omega
  set u := Fin.append (Fin.append (fun k ↦ (chosenBoundaryBasis C c (j + 1 + 1) (j + 1) k :
    C.X (j + 1))) fun k ↦ C.iCycles (j + 1) (y (j + 1) k)) (chosenBoundaryLift C c (j + 1) j) ∘
      Fin.cast hn₂ with hu
  rw [torsionBracket_eq_det_append (basis ζ g c) _ _ hj _ _ _ _ hn₁,
    torsionBracketWithHomology_eq_det_append c _ _ _ _ _ _ _ _ _ hn₂, ← hu,
    basis_det_eq_mul ζ g c (j + 1) _ u (g (j + 1 - 1)), Basis.det_self, mul_one]
  · intro k
    obtain ⟨k, rfl⟩ := (finCongr hn₂).symm.surjective k
    -- The index `k` of `u` sits in the cone family at the index with the same value.
    have hk (k' : Fin _) (hk' : (k : ℕ) = k') :
        Fin.cast hn₁ (Fin.castAdd (m (j + 1 - 1)) (Fin.cast hn₂.symm k)) = k' :=
      Fin.ext hk'
    simp only [hu, Function.comp_apply, finCongr_symm, finCongr_apply]
    induction k using Fin.addCases with
    | left k =>
      rw [hk (Fin.castAdd _ k) (by simp), Fin.append_left, coe_coneBoundaryBasis]
      simp
    | right k =>
      rw [hk (Fin.natAdd _ (Fin.castAdd _ k)) (by simp)]
      simp [coneLift]
  · intro k
    have hk : Fin.cast hn₁ (Fin.natAdd (n (j + 1)) k) =
        Fin.natAdd _ (Fin.natAdd _ (Fin.cast hm k)) :=
      Fin.ext (by simp; omega)
    simp only [Function.comp_apply, hk, Fin.append_right, coneLift]
    exact inlX_hom_cast ζ g (add_sub_cancel_right j 1) k _ _

include hG hy hζ in
/-- *The torsion with homology bases is the torsion of a mapping cone.* Let
$`\zeta : G \longrightarrow C` be a chain map from a complex {lean}`G` with zero differential, with
bases $`g(i)` of $`G_i`, which carries each basis vector $`g(i, k)` to a cycle representing the
vector $`h(i, k)` of a basis of $`H_i(C)`. Then the mapping cone of {lean}`ζ` is acyclic
({name}`acyclic_homotopyCofiber_of_bijective`, applied to
{name}`moduleCatHomologyClass_bijective_of_basis`), and its torsion, for the basis
{name}`homotopyCofiber.basis` made of the basis of $`C_i` followed by that of $`G_{i-1}`, is the
torsion $`\tau(C, c, h)` of {lean}`C` with the homology bases {lean}`h`. -/
theorem reidemeisterTorsion_homotopyCofiber_eq_reidemeisterTorsionWithHomology {n : ℤ → ℕ}
    (c : ∀ i, Basis (Fin (n i)) F (C.X i)) :
    (homotopyCofiber ζ).reidemeisterTorsion (basis ζ g c) =
      C.reidemeisterTorsionWithHomology c h := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · rw [reidemeisterTorsionWithHomology_of_not_finite _ _ _ hn,
      reidemeisterTorsion_of_not_finite _ _ fun h' ↦ hn (h'.subset fun i hi ↦ by
        simp only [Set.mem_ofPred_eq] at hi ⊢
        omega)]
  have hn' : {i | n i + m (i - 1) ≠ 0}.Finite := by
    refine (hn.union (hn.image (· + 1))).subset fun i hi ↦ ?_
    by_cases h0 : n i = 0
    · refine Or.inr ⟨i - 1, fun h1 ↦ hi ?_, by simp⟩
      have := Module.Finite.of_basis (c (i - 1))
      have := C.finrank_homology_le_finrank_X (i - 1)
      rw [finrank_eq_card_basis (h (i - 1)), finrank_eq_card_basis (c (i - 1))] at this
      simp only [Fintype.card_fin] at this
      omega
    · exact Or.inl h0
  have hacyc := acyclic_homotopyCofiber_of_bijective ζ hG
    fun i ↦ moduleCatHomologyClass_bijective_of_basis C _ _ _ (g i) (h i) (y i) (hy i) (hζ i)
  rw [reidemeisterTorsionWithHomology_eq_finprod hn (fun j ↦ chosenBoundaryBasis C c (j + 1) j) y
      hy (fun j ↦ chosenBoundaryLift C c (j + 1) j) (fun j ↦ chosenBoundaryLift_spec C c (j + 1) j),
    reidemeisterTorsion_eq_finprod hn' hacyc (coneBoundaryBasis ζ hG g h y hy hζ c)
      (coneLift ζ g c) (coneLift_spec ζ hG g h y hy hζ c)]
  exact finprod_congr fun j ↦ by
    rw [torsionBracket_coneBoundaryBasis ζ hG g h y hy hζ c j (hacyc (j + 1))]

end HomologySection

section DegreewiseBijective

open homotopyCofiber

variable {K L : ChainComplex (ModuleCat F) ℤ} (ψ : K ⟶ L) (hψ : ∀ i, Function.Bijective (ψ.f i).hom)

/-- The map $`l \mapsto d(\operatorname{inlX}(\psi^{-1}(l)))` from {lean}`L.X j` to the mapping cone
in degree {lean}`j`, for a chain map {lean}`ψ` bijective in every degree. Its image is the space of
boundaries of the cone in degree {lean}`j`. -/
private def bijConeBoundaryMap (j : ℤ) : L.X j →ₗ[F] (homotopyCofiber ψ).X j :=
  ((homotopyCofiber ψ).d (j + 1) j).hom ∘ₗ (inlX ψ j (j + 1) (by simp)).hom ∘ₗ
    (LinearEquiv.ofBijective (ψ.f j).hom (hψ j)).symm.toLinearMap

private theorem bijConeBoundaryMap_apply {j a : ℤ} (ha : (ComplexShape.down ℤ).Rel j a)
    (l : L.X j) :
    bijConeBoundaryMap ψ hψ j l = (inrX ψ j).hom l -
      (inlX ψ a j ha).hom
        ((LinearEquiv.ofBijective (ψ.f a).hom (hψ a)).symm ((L.d j a).hom l)) := by
  set e := LinearEquiv.ofBijective (ψ.f j).hom (hψ j)
  set e' := LinearEquiv.ofBijective (ψ.f a).hom (hψ a)
  -- `ψ⁻¹` commutes with the differentials.
  have hd : (K.d j a).hom (e.symm l) = e'.symm ((L.d j a).hom l) := by
    rw [LinearEquiv.eq_symm_apply, LinearEquiv.ofBijective_apply, ← Hom.comm_apply]
    exact congrArg _ (e.apply_symm_apply l)
  simp only [bijConeBoundaryMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply]
  rw [homotopyCofiber_d, inlX_d_apply ψ (by simp : (ComplexShape.down ℤ).Rel (j + 1) j) ha, hd,
    sub_eq_neg_add]
  exact congrArg (_ + ·) (congrArg _ (e.apply_symm_apply l))

private theorem bijConeBoundaryMap_injective (j : ℤ) :
    Function.Injective (bijConeBoundaryMap ψ hψ j) :=
  Function.LeftInverse.injective (g := (sndX ψ j).hom) fun l ↦ by
    simp [bijConeBoundaryMap_apply ψ hψ (by simp : (ComplexShape.down ℤ).Rel j (j - 1))]

private theorem range_bijConeBoundaryMap (j : ℤ) :
    LinearMap.range (bijConeBoundaryMap ψ hψ j) =
      LinearMap.range ((homotopyCofiber ψ).d (j + 1) j).hom := by
  have hrel : (ComplexShape.down ℤ).Rel (j + 1) j := by simp
  refine le_antisymm ?_ ?_
  · rw [bijConeBoundaryMap]
    exact LinearMap.range_comp_le_range _ _
  rintro _ ⟨z, rfl⟩
  obtain ⟨⟨l, x⟩, rfl⟩ := (XEquiv ψ hrel).symm.surjective z
  -- The differential of `inrX l + inlX x` is the image of `d l + ψ x`.
  refine ⟨(L.d (j + 1) j).hom l + (ψ.f j).hom x, ?_⟩
  rw [map_add, bijConeBoundaryMap_apply ψ hψ (by simp : (ComplexShape.down ℤ).Rel j (j - 1)),
    d_comp_d_apply, map_zero, map_zero, sub_zero]
  simp [bijConeBoundaryMap, XEquiv_symm_apply]

/-- The basis of the boundaries of the mapping cone in degree {lean}`j` made of the vectors
$`d(\operatorname{inlX}(\psi^{-1}(\operatorname{cL}(j, k))))`. -/
private def bijConeBoundaryBasis {n : ℤ → ℕ} (cL : ∀ i, Basis (Fin (n i)) F (L.X i)) (j : ℤ) :
    Basis (Fin (n j)) F (LinearMap.range ((homotopyCofiber ψ).d (j + 1) j).hom) :=
  (cL j).map ((LinearEquiv.ofInjective _ (bijConeBoundaryMap_injective ψ hψ j)).trans
    (LinearEquiv.ofEq _ _ (range_bijConeBoundaryMap ψ hψ j)))

private theorem coe_bijConeBoundaryBasis {n : ℤ → ℕ} (cL : ∀ i, Basis (Fin (n i)) F (L.X i))
    (j : ℤ) (k : Fin (n j)) :
    (bijConeBoundaryBasis ψ hψ cL j k : (homotopyCofiber ψ).X j) =
      bijConeBoundaryMap ψ hψ j (cL j k) := by
  rw [bijConeBoundaryBasis, Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- The basis $`\psi^{-1}(\operatorname{cL}(i))` of {lean}`K.X i`. -/
private def bijBasis {n : ℤ → ℕ} (cL : ∀ i, Basis (Fin (n i)) F (L.X i)) (i : ℤ) :
    Basis (Fin (n i)) F (K.X i) :=
  (cL i).map (LinearEquiv.ofBijective (ψ.f i).hom (hψ i)).symm

/-- The lifts $`\operatorname{inlX}(\psi^{-1}(\operatorname{cL}(j, k)))` to the cone in degree
$`j + 1` of the basis {name}`bijConeBoundaryBasis` of its boundaries in degree {lean}`j`. -/
private def bijConeLift {n : ℤ → ℕ} (cL : ∀ i, Basis (Fin (n i)) F (L.X i)) (j : ℤ)
    (k : Fin (n j)) : (homotopyCofiber ψ).X (j + 1) :=
  (inlX ψ j (j + 1) (by simp)).hom (bijBasis ψ hψ cL j k)

private theorem bijConeLift_spec {n : ℤ → ℕ} (cL : ∀ i, Basis (Fin (n i)) F (L.X i)) (j : ℤ)
    (k : Fin (n j)) :
    ((homotopyCofiber ψ).d (j + 1) j).hom (bijConeLift ψ hψ cL j k) =
      bijConeBoundaryBasis ψ hψ cL j k := by
  rw [coe_bijConeBoundaryBasis, bijConeLift, bijBasis, Basis.map_apply, bijConeBoundaryMap,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

variable {n : ℤ → ℕ} (cK : ∀ i, Basis (Fin (n i)) F (K.X i))
  (cL : ∀ i, Basis (Fin (n i)) F (L.X i))

/-- The determinant of the basis $`\psi^{-1}(\operatorname{cL}(i))` with respect to {lean}`cK i` is
the inverse of the determinant of the matrix of {lean}`ψ.f i` in the bases {lean}`cK i` and
{lean}`cL i`. -/
private theorem det_bijBasis (i : ℤ) :
    (cK i).det (bijBasis ψ hψ cL i) =
      (LinearMap.toMatrix (cK i) (cL i) (ψ.f i).hom).det⁻¹ := by
  set e := LinearEquiv.ofBijective (ψ.f i).hom (hψ i)
  have he : (LinearMap.toMatrix (cK i) (cL i) (ψ.f i).hom).det = (cL i).det ((cK i).map e) := by
    rw [Basis.det_map_eq_det_toMatrix]
    -- `e` is `ψ.f i` as a linear equivalence.
    exact congrArg (fun g ↦ (LinearMap.toMatrix (cK i) (cL i) g).det)
      (LinearMap.ext fun x ↦ (LinearEquiv.ofBijective_apply _ x).symm)
  -- `(cK i).det (e⁻¹ ∘ cL i) = ((cK i).map e).det (cL i)`, inverse to `(cL i).det ((cK i).map e)`.
  rw [he, bijBasis, Basis.coe_map, ← Basis.det_map]
  exact eq_inv_of_mul_eq_one_left (by rw [Basis.det_mul_det, Basis.det_self])

/-- Every vector of $`\operatorname{inlX}(K_j)` is a linear combination of the lifts
$`\operatorname{inlX}(\psi^{-1}(\operatorname{cL}(j)))`. -/
private theorem inlX_mem_span_range_bijConeLift (j : ℤ)
    (hrel : (ComplexShape.down ℤ).Rel (j + 1) j) (y : K.X j) : (inlX ψ j (j + 1) hrel).hom y ∈
      Submodule.span F (Set.range (bijConeLift ψ hψ cL j)) := by
  have : Set.range (bijConeLift ψ hψ cL j) =
      (inlX ψ j (j + 1) hrel).hom '' Set.range (bijBasis ψ hψ cL j) := by
    ext
    simp [bijConeLift]
  rw [this, Submodule.span_image, (bijBasis ψ hψ cL j).span_eq]
  exact Submodule.mem_map_of_mem Submodule.mem_top

/-- The boundary basis of the mapping cone in degree $`j + 1` is
$`\operatorname{inrX}(\operatorname{cL}(j + 1))` minus the vectors
$`\operatorname{inlX}(\psi^{-1}(d(\operatorname{cL}(j + 1))))` of $`\operatorname{inlX}(K_j)`. -/
private theorem coe_bijConeBoundaryBasis_add_one (j : ℤ)
    (hrel : (ComplexShape.down ℤ).Rel (j + 1) j) :
    (fun k ↦ (bijConeBoundaryBasis ψ hψ cL (j + 1) k : (homotopyCofiber ψ).X (j + 1))) =
      (fun k ↦ (inrX ψ (j + 1)).hom (cL (j + 1) k)) +
        fun k ↦ -(inlX ψ j (j + 1) hrel).hom
          ((LinearEquiv.ofBijective (ψ.f j).hom (hψ j)).symm
            ((L.d (j + 1) j).hom (cL (j + 1) k))) := by
  ext k
  rw [coe_bijConeBoundaryBasis, bijConeBoundaryMap_apply ψ hψ hrel, Pi.add_apply, sub_eq_add_neg]

include hψ in
/-- The bracket of the mapping cone in degree $`j + 1` is the inverse of the determinant of the
matrix of {lean}`ψ.f j`. -/
private theorem torsionBracket_bijConeBoundaryBasis (j : ℤ)
    (hj : (homotopyCofiber ψ).ExactAt (j + 1)) :
    torsionBracket (basis ψ cK cL) (by simp) (by simp) hj (bijConeBoundaryBasis ψ hψ cL (j + 1))
        (bijConeBoundaryBasis ψ hψ cL j) (bijConeLift ψ hψ cL j) (bijConeLift_spec ψ hψ cL j) =
      (LinearMap.toMatrix (cK j) (cL j) (ψ.f j).hom).det⁻¹ := by
  have hrel : (ComplexShape.down ℤ).Rel (j + 1) j := by simp
  have hn : n (j + 1) + n (j + 1 - 1) = n (j + 1) + n j := by rw [add_sub_cancel_right]
  rw [torsionBracket_eq_det_append (basis ψ cK cL) _ _ hj _ _ _ _ hn]
  -- The boundary basis in degree `j + 1` is `inrX (cL (j + 1))` plus linear combinations of the
  -- lifts `inlX (ψ⁻¹ (cL j))`, which do not change the determinant.
  set f := (basis ψ cK cL (j + 1)).det.domDomCongr (finCongr hn)
  have hf (v : Fin (n (j + 1) + n j) → (homotopyCofiber ψ).X (j + 1)) :
      (basis ψ cK cL (j + 1)).det (v ∘ Fin.cast hn) = f v := by
    rw [AlternatingMap.domDomCongr_apply, funext (finCongr_apply hn)]
  rw [hf, coe_bijConeBoundaryBasis_add_one ψ hψ cL j hrel,
    AlternatingMap.map_append_add_of_mem_span _ _ _ _
      fun k ↦ neg_mem (inlX_mem_span_range_bijConeLift ψ hψ cL j hrel _), ← hf]
  -- The first block is `inrX (cL (j + 1))` and the second is `inlX (ψ⁻¹ (cL j))`.
  set w := Fin.append (fun k ↦ (inrX ψ (j + 1)).hom (cL (j + 1) k)) (bijConeLift ψ hψ cL j) ∘
    Fin.cast hn
  have hu (k : Fin (n (j + 1))) : w (Fin.castAdd _ k) = (inrX ψ (j + 1)).hom (cL (j + 1) k) := by
    simp [w]
  have hv (k : Fin (n (j + 1 - 1))) :
      w (Fin.natAdd _ k) = (inlX ψ (j + 1 - 1) (j + 1) (by simp)).hom (bijBasis ψ hψ cL _ k) := by
    have hk : Fin.cast hn (Fin.natAdd (n (j + 1)) k) =
        Fin.natAdd (n (j + 1)) (Fin.cast (by simp) k) :=
      Fin.ext (by simp)
    simp only [w, Function.comp_apply, hk, Fin.append_right, bijConeLift]
    exact inlX_hom_cast ψ (bijBasis ψ hψ cL) (add_sub_cancel_right j 1) k _ _
  rw [basis_det_eq_mul ψ cK cL (j + 1) w _ _ hu hv, Basis.det_self, one_mul,
    det_bijBasis ψ hψ cK cL]
  -- The degrees `j + 1 - 1` and `j` are only propositionally equal.
  exact congrArg (fun a ↦ (LinearMap.toMatrix (cK a) (cL a) (ψ.f a).hom).det⁻¹)
    (add_sub_cancel_right j 1)

include hψ in
/-- *The torsion of the mapping cone of a degreewise isomorphism.* Let $`\psi : K \longrightarrow L`
be a chain map of based complexes over a field that is bijective in every degree, with bases
$`\operatorname{cK}(i)` of $`K_i` and $`\operatorname{cL}(i)` of $`L_i` of the same size, only
finitely many of them nonempty. Its mapping cone is acyclic, and its torsion, for the basis
{name}`homotopyCofiber.basis` made of the basis of $`L_i` followed by that of $`K_{i-1}`, is
$`\prod_i \det(\psi_i)^{-(-1)^i}`, where $`\det (\psi_i)` is the determinant of the matrix of
$`\psi_i` in the bases $`\operatorname{cK}(i)` and $`\operatorname{cL}(i)`. Neither {lean}`K` nor
{lean}`L` need be acyclic. For complexes {lean}`K` and {lean}`L` concentrated in degree $`0` with
$`K_0 = L_0 = F`, the cone is the two-term complex $`F \xrightarrow{\psi_0} F` in degrees $`1` and
$`0`, of torsion $`\psi_0^{-1}`. -/
theorem reidemeisterTorsion_homotopyCofiber_of_forall_bijective (hn : {i | n i ≠ 0}.Finite) :
    (homotopyCofiber ψ).reidemeisterTorsion (basis ψ cK cL) =
      (∏ᶠ i : ℤ, (LinearMap.toMatrix (cK i) (cL i) (ψ.f i).hom).det ^ (i.negOnePow : ℤ))⁻¹ := by
  have hn' : {i | n i + n (i - 1) ≠ 0}.Finite := by
    refine (hn.union (hn.image (· + 1))).subset fun i hi ↦ ?_
    by_cases h0 : n i = 0
    · exact Or.inr ⟨i - 1, fun h1 ↦ hi (by simp_all), by simp⟩
    · exact Or.inl h0
  -- `ψ` is an isomorphism, so its mapping cone is acyclic.
  have (i : ℤ) : IsIso (ψ.f i) := (ConcreteCategory.isIso_iff_bijective _).2 (hψ i)
  have := Hom.isIso_of_components ψ
  have hacyc := homotopyCofiber.acyclic_of_quasiIso ψ fun j ↦ ⟨j + 1, by simp⟩
  rw [reidemeisterTorsion_eq_finprod hn' hacyc (bijConeBoundaryBasis ψ hψ cL)
    (bijConeLift ψ hψ cL) (bijConeLift_spec ψ hψ cL), ← finprod_inv_distrib]
  exact finprod_congr fun j ↦ by
    rw [torsionBracket_bijConeBoundaryBasis ψ hψ cK cL j (hacyc (j + 1)), inv_zpow]

end DegreewiseBijective

end HomologicalComplex
