/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.LinearAlgebra.ExteriorPower.Volume
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior operator of a sesquilinear form

Let $`M` be a finite free module over a commutative ring $`R`, $`\sigma : R \to R` a ring
endomorphism, $`H : M \to M \to R` a $`\sigma`-sesquilinear form and
$`\operatorname{vol} : \bigwedge_R^{\operatorname{finrank}(R, M)} M \simeq_{R} R` a trivialisation
of the top exterior power. For complementary degrees $`k + l = \operatorname{finrank}(R, M)` there
is exactly one $`\sigma`-semilinear operator $`L : \bigwedge_R^l M \to \bigwedge_R^k M` whose wedge
pairing reproduces the Gram pairing of $`H` on $`\bigwedge_R^l M`:

  $`\operatorname{vol} (L (u_1 \land \cdots \land u_l) \land y) = \det [H u_i (\cdot)] (y)`.

This is the conjugate-linear Hodge star of Ichino and Prasanna: for $`M` four-dimensional over a
quadratic extension $`E/F` with its Galois involution $`\sigma` and $`k = l = 2`, it is the operator
on $`\bigwedge^2 M` which, for Hermitian $`H`, squares to the volume of $`H`; this relation is what
turns $`\bigwedge^2 M` into a module over a quaternion algebra (not done here). Since the wedge
pairing is perfect, $`L` is the composite of the Gram map ($`\sigma`-semilinear, from
$`\bigwedge_R^l M` to $`(\bigwedge_R^l M)^*`) of {name}`LinearMap.sesqExteriorPower` with the
inverse of the wedge pairing $`\bigwedge_R^k M \simeq_{R} (\bigwedge_R^l M)^*`. Neither Hermitian
symmetry nor nondegeneracy of $`H` is needed for its existence.

For involutive $`\sigma` and Hermitian $`H`, the operators in the two complementary degrees compose
to $`(-1)^{k \cdot l}` times the volume {name}`LinearMap.sesqVolume` of $`H` (Ichino–Prasanna,
Proposition 5.3); nondegeneracy of $`H` is not needed. Over an integral domain the involutivity of
$`\sigma` can be dropped, provided $`\operatorname{finrank}(R, M) \ne 0`.

The square determines how the operator interacts with the Gram forms. The Gram form of $`L(x)`
against $`y` is $`(-1)^{k \cdot l}` times the volume $`J` of $`H` times the wedge pairing of $`x`
and $`y`, and $`L` scales the Gram form by $`J` up to exchanging its arguments. On the middle
exterior power this says that $`(x, y) \mapsto h(L(x), y)` is symmetric up to the sign $`(-1)^k` and
that $`\sigma(h(L(x), L(y))) = J \cdot h(x, y)`; for a trace-zero $`i` ($`\sigma i = -i`) and the
skew-Hermitian form $`b = i \cdot h` these are the identities $`b(L(x), y) = b(L(y), x)` and
$`\sigma(b(L(x), L(y))) = -J \cdot b(x, y)` of Ichino–Prasanna, Lemma 5.4, on $`\bigwedge^2` of a
four-dimensional space. They are what make the form $`b(x, y) - J^{-1} j \, b(L(x), y)` sesquilinear
for the quaternionic action in which $`j` acts by $`L`.

## Main definitions

* {forward}`LinearMap.IsExteriorStar` (of $`H`, $`\operatorname{vol}`, $`hkl` and $`L`): $`L`
  satisfies the defining wedge-pairing identity on pure wedges.
* {forward}`LinearMap.exteriorStar` (of $`H`, $`\operatorname{vol}` and $`hkl`): the exterior
  operator.

## Main results

* {forward}`LinearMap.isExteriorStar_iff`: the defining identity holds on pure wedges if and only if
  it holds on all of $`\bigwedge_R^l M`.
* {forward}`LinearMap.IsExteriorStar.map_similitude`: the exterior operator intertwines the actions
  of a similitude up to the factor $`\nu^l \cdot (\det g)^{-1}`, that is
  $`L \circ \bigwedge^l g = (\nu^l / \det g) \cdot (\bigwedge^k g \circ L)`. The determinant is a
  unit over any commutative ring. See the determinant-cleared identity
  {forward}`LinearMap.IsExteriorStar.det_smul_map_similitude`, which only needs $`g` to be a
  surjective endomorphism.
* {forward}`LinearMap.isExteriorStar_iff_eq` and {forward}`LinearMap.existsUnique_isExteriorStar`:
  the exterior operator exists and is unique.
* {forward}`LinearMap.exteriorStar_zero`: the operator of the zero form vanishes in positive degree.
* {forward}`LinearMap.smul_exteriorStar_of_apply_eq_mul`: replacing $`\operatorname{vol}` by
  $`\alpha \cdot \operatorname{vol}` replaces the operator by $`\alpha^{-1}` times it.
* {forward}`LinearMap.BilinForm.exteriorStar_eq_hodgeStar_symm`: for $`\sigma = id` and a perfect
  (bijective) bilinear form, the exterior operator is the inverse of Mathlib's
  {name}`exteriorPower.hodgeStar`.
* {forward}`LinearMap.IsOrthoᵢ.smul_exteriorStar_exteriorPower`: for a basis orthogonal for $`H`,
  the operator sends each exterior-power basis vector to a multiple of the complementary one.
* {forward}`LinearMap.exteriorStar_comp`: precomposing the first argument of $`H` with an
  endomorphism $`f` precomposes the operator with {name}`exteriorPower.map` applied to $`l` and
  $`f`.
* {forward}`LinearMap.exteriorStar_smul`: scaling the form by $`c` scales the operator by $`c^l`.
* {forward}`LinearMap.IsOrthoᵢ.exteriorStar_exteriorStar`: the square of the operator in an
  orthogonal basis.
* {forward}`LinearMap.IsSymm.exteriorStar_exteriorStar`: *the square of the exterior operator*, for
  an involutive $`\sigma` and a Hermitian $`H`.
* {forward}`LinearMap.IsSymm.exteriorStar_exteriorStar_of_isDomain`: the same over an integral
  domain, with no assumption on $`\sigma`.
* {forward}`LinearMap.IsExteriorStar.comp_self`: over an integral domain,
  $`L \circ L = (-1)^k \cdot \operatorname{vol}(H)` on the middle exterior power for every Hermitian
  $`H`, with no assumption on $`\sigma`.
* {forward}`LinearMap.IsSymm.sesqExteriorPower_exteriorStar_apply`,
  {forward}`LinearMap.IsSymm.sesqExteriorPower_exteriorStar_exteriorStar`: the Gram form of $`H`
  against the exterior operator, for an involutive $`\sigma` and a Hermitian $`H`.
* {forward}`LinearMap.IsExteriorStar.sesqExteriorPower_apply_comm`,
  {forward}`LinearMap.IsExteriorStar.apply_sesqExteriorPower_apply_apply`: the same on the middle
  exterior power over an integral domain, with no assumption on $`\sigma`.
* {forward}`LinearMap.IsExteriorStar.smul_sesqExteriorPower_apply_comm`,
  {forward}`LinearMap.IsExteriorStar.apply_smul_sesqExteriorPower_apply_apply`: *the skew-pairing
  identities* (Ichino–Prasanna, Lemma 5.4) for the skew-Hermitian form $`i \cdot h` with
  $`\sigma i = -i`.

## Implementation notes

The square is computed basis-free except in one place. Writing $`H(x, y) = S(x, g(y)) = S(g(x), y)`,
where $`S` is the form making an ordered basis orthonormal and $`g` is the endomorphism whose matrix
is the Gram matrix of $`H`, the operator of $`H` is that of $`S` precomposed with $`\bigwedge g`
({forward}`LinearMap.exteriorStar_comp`) and the volume of $`H` is $`\det g` times that of $`S`
({name}`LinearMap.sesqVolume_compl₂`). The identity then follows from the orthonormal case, an
instance of {forward}`LinearMap.IsOrthoᵢ.exteriorStar_exteriorStar`, together with
$`\operatorname{vol}((\bigwedge g)(x) \wedge (\bigwedge g)(y)) = \det g \cdot \operatorname{vol}(x \wedge y)`.

## References

* A. Ichino and K. Prasanna, _Hodge classes and the Jacquet–Langlands correspondence_,
  §5.2 (pp. 27–31), Proposition 5.3, Lemma 5.4, Remark 5.5 and Proposition 5.6, (5.7)–(5.10).
-/

public section

noncomputable section

open Module exteriorPower

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R} {k l : ℕ}

/-- {lean}`L` is the _exterior operator_ of the {lean}`σ`-sesquilinear form {lean}`H` relative to
the trivialisation {lean}`vol` of the top exterior power: for every pure wedge
$`u_1 \land \cdots \land u_l` and every $`y` in {lean}`⋀[R]^l M`, the wedge pairing of
$`L (u_1 \land \cdots \land u_l)` with $`y` is the determinant pairing of
$`H u_1 \land \cdots \land H u_l` with $`y` (Ichino–Prasanna, §5.2). -/
def IsExteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) (L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M) : Prop :=
  ∀ (u : Fin l → M) (y : ⋀[R]^l M),
    wedgePairing vol hkl (L (ιMulti R l u)) y = pairingDual R M l (ιMulti R l fun i ↦ H (u i)) y

/-- The definition of {name}`LinearMap.IsExteriorStar`: the defining identity on pure wedges. -/
theorem isExteriorStar_def {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
    {hkl : k + l = finrank R M} {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} :
    IsExteriorStar H vol hkl L ↔ ∀ (u : Fin l → M) (y : ⋀[R]^l M),
      wedgePairing vol hkl (L (ιMulti R l u)) y =
        pairingDual R M l (ιMulti R l fun i ↦ H (u i)) y :=
  Iff.rfl

/-- An exterior operator satisfies the defining identity on every pure wedge. -/
theorem IsExteriorStar.wedgePairing_apply_ιMulti {H : M →ₛₗ[σ] M →ₗ[R] R}
    {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} {hkl : k + l = finrank R M}
    {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} (hL : IsExteriorStar H vol hkl L) (u : Fin l → M)
    (y : ⋀[R]^l M) :
    wedgePairing vol hkl (L (ιMulti R l u)) y = pairingDual R M l (ιMulti R l fun i ↦ H (u i)) y :=
  hL u y

/-- The defining identity of the exterior operator holds on pure wedges if and only if it holds on
every element of {lean}`⋀[R]^l M`, with the Gram form {lean}`H.sesqExteriorPower l` on the right. -/
theorem isExteriorStar_iff {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
    {hkl : k + l = finrank R M} {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} :
    IsExteriorStar H vol hkl L ↔
      ∀ x y, wedgePairing vol hkl (L x) y = H.sesqExteriorPower l x y := by
  refine ⟨fun h x y ↦ ?_, fun h u y ↦ by rw [h, sesqExteriorPower_ιMulti_eq_pairingDual H]⟩
  have hcomp : (wedgePairing vol hkl).comp L = H.sesqExteriorPower l :=
    ext_on_range (ιMulti_span R l M) fun u ↦ LinearMap.ext fun y ↦ by
      rw [comp_apply, h, sesqExteriorPower_ιMulti_eq_pairingDual H]
  exact congr_fun₂ hcomp x y

section Similitude

variable {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
variable [Module.Free R M] {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
variable [Module.Finite R M] {hkl : k + l = finrank R M}
  {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M}

/-- *Equivariance of the exterior operator*, with the determinant cleared, for a surjective
endomorphism {lean}`g` multiplying {lean}`H` by {lean}`ν`. The scalar $`\nu^l \cdot (1 : R)` uses
only the action of the multiplier on the coefficient ring. -/
theorem IsExteriorStar.det_smul_map_similitude (hL : IsExteriorStar H vol hkl L)
    {g : M →ₗ[R] M} (hg_surj : Function.Surjective g) (ν : S)
    (hg : ∀ x y, H (g x) (g y) = ν • H x y) (x : ⋀[R]^l M) :
    LinearMap.det g • L (exteriorPower.map l g x) =
      (ν ^ l • (1 : R)) • exteriorPower.map k g (L x) := by
  -- Test against transformed vectors so that both pairings scale by known factors.
  refine (wedgePairing vol hkl).toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := exteriorPower.map_surjective (n := l) hg_surj y
  have hdet := LinearMap.congr_fun₂ (wedge_compr₂_compl₁₂_exteriorPower_map_eq_det_smul rfl hkl
    vol.toLinearMap g) (L x) z
  simp only [compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul] at hdet
  simp only [toPerfPair_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hdet,
    isExteriorStar_iff.mp hL, sesqExteriorPower_map_map_of_similitude (ν := ν) (f := g) hg]
  rw [smul_one_mul, mul_smul_comm]

/-- A similitude whose determinant equals the induced multiplier intertwines the two
exterior actions exactly. In middle degree its exterior action commutes with {lean}`L`. -/
theorem IsExteriorStar.map_similitude_of_det_eq (hL : IsExteriorStar H vol hkl L)
    (g : M ≃ₗ[R] M) {ν : S} (hg : ∀ x y, H (g x) (g y) = ν • H x y)
    (hd : LinearMap.det g.toLinearMap = ν ^ l • (1 : R)) (x : ⋀[R]^l M) :
    L (exteriorPower.map l g.toLinearMap x) = exteriorPower.map k g.toLinearMap (L x) := by
  rw [← g.isUnit_det'.smul_left_cancel, hL.det_smul_map_similitude g.surjective ν hg, hd]

/-- *Equivariance under similitudes* (Ichino–Prasanna, equation (5.10) for $`k = l = 2`).
The multiplier $`\nu^l` acts on the inverse determinant in the coefficient ring. The form need
not satisfy any symmetry assumption. -/
theorem IsExteriorStar.map_similitude (hL : IsExteriorStar H vol hkl L)
    (g : M ≃ₗ[R] M) (ν : S) (hg : ∀ x y, H (g x) (g y) = ν • H x y) (x : ⋀[R]^l M) :
    L (exteriorPower.map l g.toLinearMap x) =
      (ν ^ l • (↑(LinearEquiv.det g)⁻¹ : R)) • exteriorPower.map k g.toLinearMap (L x) := by
  rw [← g.isUnit_det'.smul_left_cancel, hL.det_smul_map_similitude g.surjective ν hg, smul_smul,
    ← LinearEquiv.coe_det, mul_smul_comm, Units.mul_inv]

end Similitude

variable [Module.Finite R M] [Module.Free R M]

/-- The _exterior operator_ {lean}`⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M` of a {lean}`σ`-sesquilinear form
{lean}`H` relative to a trivialisation {lean}`vol` of the top exterior power, for complementary
degrees {lean}`k + l = finrank R M`: the unique {lean}`σ`-semilinear map with
$`\operatorname{vol}(\operatorname{exteriorStar}(x) \wedge y) = \operatorname{sesqExteriorPower}(H, l)(x, y)`
({forward}`LinearMap.isExteriorStar_iff_eq`). It is the Gram map of {lean}`H` on {lean}`⋀[R]^l M`
followed by the inverse of the perfect wedge pairing. -/
def exteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M :=
  ((wedgePairing vol hkl).toPerfPair.symm : Dual R (⋀[R]^l M) →ₗ[R] ⋀[R]^k M) ∘ₛₗ
    H.sesqExteriorPower l

/-- The defining identity of the exterior operator: its wedge pairing with {lean}`y` is the Gram
pairing of {lean}`H` on {lean}`⋀[R]^l M`. It is not a {tactic}`simp` lemma: {tactic}`simp` unfolds
the abbreviation {name}`exteriorPower.wedgePairing` before it could apply. -/
theorem wedgePairing_exteriorStar_apply (H : M →ₛₗ[σ] M →ₗ[R] R)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) (x y : ⋀[R]^l M) :
    wedgePairing vol hkl (H.exteriorStar vol hkl x) y = H.sesqExteriorPower l x y := by
  rw [← toPerfPair_apply, exteriorStar, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- The exterior operator satisfies the defining identity of {name}`LinearMap.IsExteriorStar`. -/
theorem isExteriorStar_exteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) :
    IsExteriorStar H vol hkl (H.exteriorStar vol hkl) :=
  isExteriorStar_iff.2 (wedgePairing_exteriorStar_apply H vol hkl)

/-- An operator is the exterior operator of {lean}`H` if and only if it satisfies the defining
wedge-pairing identity. -/
theorem isExteriorStar_iff_eq {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
    {hkl : k + l = finrank R M} {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} :
    IsExteriorStar H vol hkl L ↔ L = H.exteriorStar vol hkl := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ (wedgePairing vol hkl).toPerfPair.injective ?_,
    fun h ↦ h ▸ isExteriorStar_exteriorStar H vol hkl⟩
  refine LinearMap.ext fun y ↦ ?_
  rw [toPerfPair_apply, toPerfPair_apply, wedgePairing_exteriorStar_apply,
    isExteriorStar_iff.1 h]

/-- *Existence and uniqueness of the exterior operator* (Ichino–Prasanna, §5.2): for every
{lean}`σ`-sesquilinear form {lean}`H` and trivialisation {lean}`vol` of the top exterior power there
is exactly one {lean}`σ`-semilinear $`L : \bigwedge_R^l M \to \bigwedge_R^k M` with the defining
wedge-pairing identity. -/
theorem existsUnique_isExteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) :
    ∃! L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M, IsExteriorStar H vol hkl L :=
  ⟨H.exteriorStar vol hkl, isExteriorStar_exteriorStar H vol hkl,
    fun _ ↦ isExteriorStar_iff_eq.1⟩

/-- In positive degree the exterior operator of the zero form is zero. -/
@[simp]
theorem exteriorStar_zero [NeZero l] (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) : (0 : M →ₛₗ[σ] M →ₗ[R] R).exteriorStar vol hkl = 0 := by
  rw [exteriorStar, sesqExteriorPower_zero, comp_zero]

/-- *Rescaling the trivialisation*: if $`\operatorname{vol}' = \alpha \cdot \operatorname{vol}`,
then {lean}`α` times the exterior operator for {lean}`vol'` is the exterior operator for
{lean}`vol`. Since {lean}`vol` and {lean}`vol'` are both isomorphisms, {lean}`α` is a unit, so the
operator for $`\alpha \cdot \operatorname{vol}` is $`\alpha^{-1}` times the operator for
{lean}`vol`. -/
theorem smul_exteriorStar_of_apply_eq_mul (H : M →ₛₗ[σ] M →ₗ[R] R)
    {vol vol' : ⋀[R]^(finrank R M) M ≃ₗ[R] R} (hkl : k + l = finrank R M) {α : R}
    (h : ∀ z, vol' z = α * vol z) :
    α • H.exteriorStar vol' hkl = H.exteriorStar vol hkl := by
  refine LinearMap.ext fun x ↦ (wedgePairing vol hkl).toPerfPair.injective <|
    LinearMap.ext fun y ↦ ?_
  simp only [toPerfPair_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    ← wedgePairing_apply_of_apply_eq_mul hkl h, wedgePairing_exteriorStar_apply]

/-- For $`\sigma = id` and a perfect ({lean}`Function.Bijective B`) bilinear form {lean}`B`, the
exterior operator is the inverse of Mathlib's Hodge star {name}`exteriorPower.hodgeStar`, which is
characterised by $`\operatorname{exteriorPower}(B, l)(\star x, y) = \operatorname{vol}(x \wedge y)`.
No symmetry of {lean}`B` is needed. -/
theorem BilinForm.exteriorStar_eq_hodgeStar_symm (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) :
    LinearMap.exteriorStar B vol hkl =
      ((hodgeStar B hB vol hkl).symm : ⋀[R]^l M →ₗ[R] ⋀[R]^k M) := by
  refine (isExteriorStar_iff_eq.1 (isExteriorStar_iff.2 fun x y ↦ ?_)).symm
  obtain ⟨z, rfl⟩ := (hodgeStar B hB vol hkl).surjective x
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    BilinForm.sesqExteriorPower_eq_exteriorPower]
  simp

/-- *The exterior operator in an orthogonal basis* (Ichino–Prasanna, p. 29): if the basis {lean}`b`
is orthogonal for {lean}`H`, and {lean}`s` and {lean}`t` are complementary sets of indices of sizes
{lean}`k` and {lean}`l`, then
$`\operatorname{vol}(\operatorname{topVector}(b)) \cdot L(e_t) = \operatorname{sign}(s) \cdot \left(\prod_{i \in t} H(b(i), b(i))\right) \cdot e_s`,
where $`e_s` is the exterior-power basis vector of {lean}`s` and $`\operatorname{sign}(s)` its
shuffle sign. As {lean}`vol b.topVector` is a unit, this determines $`L` on every basis vector. -/
theorem IsOrthoᵢ.smul_exteriorStar_exteriorPower [Nontrivial R] {H : M →ₛₗ[σ] M →ₗ[R] R}
    {ι : Type*} [LinearOrder ι] [Fintype ι] {b : Basis ι R M} (hH : H.IsOrthoᵢ b)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)
    {s : Set.powersetCard ι k} {t : Set.powersetCard ι l} (hst : Disjoint s.val t.val) :
    vol b.topVector • H.exteriorStar vol hkl (b.exteriorPower l t) =
      Set.powersetCard.sign s • (∏ i ∈ (t : Finset ι), H (b i) (b i)) •
        b.exteriorPower k s := by
  have hcard : k + l = Fintype.card ι := hkl.trans (finrank_eq_card_basis b)
  have hs : s = Set.powersetCard.compl hcard t :=
    (Set.powersetCard.disjoint_iff_eq_compl hcard).1 hst
  refine (wedgePairing vol hkl).toPerfPair.injective ((b.exteriorPower l).ext fun u ↦ ?_)
  simp only [toPerfPair_apply, map_smul, map_zsmul_unit, LinearMap.smul_apply,
    wedgePairing_exteriorStar_apply, hH.sesqExteriorPower_exteriorPower,
    wedgePairing_basis_exteriorPower vol hkl b, Set.powersetCard.disjoint_iff_eq_compl hcard, hs,
    (Set.powersetCard.compl hcard).apply_eq_iff_eq]
  rcases eq_or_ne t u with rfl | htu
  · -- The two shuffle signs cancel, as `sign ^ 2 = 1`.
    have hsign :=
      Int.cast_units_sq (R := R) (Set.powersetCard.sign (Set.powersetCard.compl hcard t))
    simp only [ite_true, Units.smul_def, zsmul_eq_mul, smul_eq_mul]
    linear_combination (-(vol b.topVector * ∏ i ∈ (t : Finset ι), H (b i) (b i))) * hsign
  · simp [htu]

/-- Precomposing the first argument of {lean}`H` with an {lean}`R`-linear endomorphism {lean}`f`
precomposes the exterior operator with {lean}`exteriorPower.map l f`. -/
theorem exteriorStar_comp (H : M →ₛₗ[σ] M →ₗ[R] R) (f : M →ₗ[R] M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) :
    (H.comp f).exteriorStar vol hkl = H.exteriorStar vol hkl ∘ₛₗ exteriorPower.map l f :=
  (isExteriorStar_iff_eq.1 (isExteriorStar_iff.2 fun x y ↦ by
    rw [comp_apply, wedgePairing_exteriorStar_apply, sesqExteriorPower_comp_apply])).symm

/-- Scaling the form by {lean}`c` scales its exterior operator {lean}`⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M` by
$`c^l`. -/
@[simp]
theorem exteriorStar_smul (c : R) (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) :
    (c • H).exteriorStar vol hkl = c ^ l • H.exteriorStar vol hkl :=
  (isExteriorStar_iff_eq.1 (isExteriorStar_iff.2 fun x y ↦ by
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, wedgePairing_exteriorStar_apply,
      sesqExteriorPower_smul, LinearMap.smul_apply, LinearMap.smul_apply])).symm

/-- *The square of the exterior operator in an orthogonal basis*: if {lean}`σ` is involutive and the
basis {lean}`b` is orthogonal for {lean}`H` with diagonal values fixed by {lean}`σ`, then the
exterior operators in complementary degrees compose to $`(-1)^{k \cdot l}` times the volume of
{lean}`H`. -/
theorem IsOrthoᵢ.exteriorStar_exteriorStar {H : M →ₛₗ[σ] M →ₗ[R] R} {ι : Type*}
    [LinearOrder ι] [Finite ι] {b : Basis ι R M} (hH : H.IsOrthoᵢ b)
    (hσ : Function.Involutive σ) (hdiag : ∀ i, σ (H (b i) (b i)) = H (b i) (b i))
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)
    (hlk : l + k = finrank R M) (x : ⋀[R]^l M) :
    H.exteriorStar vol hlk (H.exteriorStar vol hkl x) =
      ((-1) ^ (k * l) * H.sesqVolume vol) • x := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (Module.subsingleton R (⋀[R]^l M)).elim _ _
  have := Fintype.ofFinite ι
  -- Since `σ` is involutive, the composite is `R`-linear, so it suffices to check basis vectors.
  let f : ⋀[R]^l M →ₗ[R] ⋀[R]^l M :=
    { toFun y := H.exteriorStar vol hlk (H.exteriorStar vol hkl y)
      map_add' := by simp
      map_smul' a y := by simp [hσ a] }
  suffices f = ((-1) ^ (k * l) * H.sesqVolume vol) • LinearMap.id from
    LinearMap.congr_fun this x
  refine (b.exteriorPower l).ext fun t ↦ ?_
  have hcard : k + l = Fintype.card ι := hkl.trans (finrank_eq_card_basis b)
  set s := Set.powersetCard.compl hcard t
  set c := vol b.topVector
  have hst : Disjoint s.val t.val := (Set.powersetCard.disjoint_iff_eq_compl hcard).2 rfl
  have hfix (u : Finset ι) : σ (∏ i ∈ u, H (b i) (b i)) = ∏ i ∈ u, H (b i) (b i) := by
    simp [map_prod, hdiag]
  have h₁ := hH.smul_exteriorStar_exteriorPower vol hkl hst
  have h₂ := hH.smul_exteriorStar_exteriorPower vol hlk hst.symm
  -- The volume times the norm of `c` is the product of all diagonal values.
  have hvol : σ c * c * H.sesqVolume vol = ∏ i, H (b i) (b i) := by
    have := H.sesqExteriorPower_apply_eq_mul_sesqVolume vol b.topVector b.topVector
    rw [← this, ← b.topVector_eq_exteriorPower ⟨Finset.univ, by simp [finrank_eq_card_basis b]⟩,
      hH.sesqExteriorPower_exteriorPower]
    exact ite_eq_left_of_eq_true _ _ (eq_self _)
  have hprod : (∏ i ∈ (t : Finset ι), H (b i) (b i)) * ∏ i ∈ (s : Finset ι), H (b i) (b i) =
      ∏ i, H (b i) (b i) := by
    rw [mul_comm, show (s : Finset ι) = (t : Finset ι)ᶜ from Set.powersetCard.coe_compl,
      Finset.prod_compl_mul_prod]
  have hsign := Set.powersetCard.sign_mul_sign_compl hcard t
  have hc : IsUnit c := isUnit_apply_topVector vol b
  refine ((hc.map σ).mul hc).smul_left_cancel.1 ?_
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
    smul_smul]
  calc (σ c * c) • H.exteriorStar vol hlk (H.exteriorStar vol hkl (b.exteriorPower l t))
      = c • H.exteriorStar vol hlk (c • H.exteriorStar vol hkl (b.exteriorPower l t)) := by
        rw [map_smulₛₗ, smul_smul, mul_comm]
    _ = ((Set.powersetCard.sign s * Set.powersetCard.sign t : ℤˣ) : R) •
          ((∏ i ∈ (t : Finset ι), H (b i) (b i)) * ∏ i ∈ (s : Finset ι), H (b i) (b i)) •
            b.exteriorPower l t := by
        rw [h₁, map_zsmul_unit, map_smulₛₗ, hfix, smul_comm c, smul_comm c, h₂]
        simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, Units.val_mul,
          Int.cast_mul]
        congr 1
        ring
    _ = (σ c * c * ((-1) ^ (k * l) * H.sesqVolume vol)) • b.exteriorPower l t := by
        rw [hprod, ← hvol, mul_comm (Set.powersetCard.sign s), hsign, smul_smul]
        congr 1
        push_cast
        ring

/-- *The square of the exterior operator* (Ichino–Prasanna, Proposition 5.3): if {lean}`σ` is
involutive and {lean}`H` is {lean}`σ`-Hermitian, then the exterior operators of {lean}`H` in
complementary degrees {lean}`k + l = finrank R M` compose to $`(-1)^{k \cdot l}` times the volume of
{lean}`H`. Nondegeneracy of {lean}`H` is not needed. -/
theorem IsSymm.exteriorStar_exteriorStar {H : M →ₛₗ[σ] M →ₗ[R] R} (hσ : Function.Involutive σ)
    (hH : H.IsSymm) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)
    (hlk : l + k = finrank R M) (x : ⋀[R]^l M) :
    H.exteriorStar vol hlk (H.exteriorStar vol hkl x) =
      ((-1) ^ (k * l) * H.sesqVolume vol) • x := by
  -- Write `H x y = S x (g y) = S (g x) y` for the form `S` making an ordered basis `b`
  -- orthonormal and the endomorphism `g` whose matrix is the Gram matrix of `H` in `b`.
  let ι := Free.ChooseBasisIndex R M
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let b : Basis ι R M := Free.chooseBasis R M
  let S : M →ₛₗ[σ] M →ₗ[R] R := Matrix.toLinearMapₛₗ₂ σ b b 1
  have hSb (i j : ι) : S (b i) (b j) = (1 : Matrix ι ι R) i j :=
    Matrix.toLinearMapₛₗ₂_apply_basis _ _ _ _ _
  have hS : S.IsOrthoᵢ b := isOrthoᵢ_def.2 fun i j hij ↦ by rw [hSb, Matrix.one_apply_ne hij]
  have hSdiag (i : ι) : σ (S (b i) (b i)) = S (b i) (b i) := by
    rw [hSb, Matrix.one_apply_eq, map_one]
  obtain ⟨g, h₁, h₂⟩ : ∃ g : M →ₗ[R] M, H = S.compl₂ g ∧ H = S.comp g := by
    refine ⟨Matrix.toLin b b (toMatrix₂ b b H), ext_basis b b fun i j ↦ ?_,
      ext_basis b b fun i j ↦ ?_⟩
    · simp [hSb, Matrix.toLin_self, Matrix.one_apply, toMatrix₂_apply]
    · simp [hSb, Matrix.toLin_self, Matrix.one_apply, toMatrix₂_apply, hH.eq (b j) (b i)]
  have hvol : H.sesqVolume vol = LinearMap.det g * S.sesqVolume vol := by
    rw [h₁, sesqVolume_compl₂]
  have hstar : H.exteriorStar vol hkl = S.exteriorStar vol hkl ∘ₛₗ exteriorPower.map l g := by
    rw [h₂, exteriorStar_comp]
  refine (wedgePairing vol hlk).toPerfPair.injective (LinearMap.ext fun w ↦ ?_)
  have hdet := LinearMap.congr_fun₂ (wedge_compr₂_compl₁₂_exteriorPower_map_eq_det_smul rfl hlk
    (vol : ⋀[R]^(finrank R M) M →ₗ[R] R) g) x w
  simp only [compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul] at hdet
  simp only [toPerfPair_apply]
  calc wedgePairing vol hlk (H.exteriorStar vol hlk (H.exteriorStar vol hkl x)) w
      -- Pass from `H` to `S` on both sides of the pairing.
      = wedgePairing vol hlk (S.exteriorStar vol hlk (S.exteriorStar vol hkl
          (exteriorPower.map l g x))) (exteriorPower.map k g w) := by
        rw [wedgePairing_exteriorStar_apply, hstar, comp_apply, h₁,
          sesqExteriorPower_compl₂_apply, wedgePairing_exteriorStar_apply]
    -- The orthonormal case.
    _ = ((-1) ^ (k * l) * S.sesqVolume vol) *
          wedgePairing vol hlk (exteriorPower.map l g x) (exteriorPower.map k g w) := by
        rw [hS.exteriorStar_exteriorStar hσ hSdiag vol hkl hlk, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
    -- `⋀ g` scales the pairing by `det g`, which turns the volume of `S` into that of `H`.
    _ = wedgePairing vol hlk (((-1) ^ (k * l) * H.sesqVolume vol) • x) w := by
        simp only [hdet, hvol, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring

/-- *The square of the exterior operator over a domain* (Ichino–Prasanna, Proposition 5.3): over an
integral domain, if {lean}`H` is {lean}`σ`-Hermitian and {lean}`finrank R M ≠ 0`, then the exterior
operators of {lean}`H` in complementary degrees compose to $`(-1)^{k \cdot l}` times the volume of
{lean}`H`, with no assumption on {lean}`σ`. A nonzero Hermitian form forces {lean}`σ` to be
involutive ({name}`LinearMap.IsSymm.involutive_of_ne_zero`), and for the zero form both sides
vanish. -/
theorem IsSymm.exteriorStar_exteriorStar_of_isDomain [IsDomain R] [NeZero (finrank R M)]
    {H : M →ₛₗ[σ] M →ₗ[R] R} (hH : H.IsSymm) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) (hlk : l + k = finrank R M) (x : ⋀[R]^l M) :
    H.exteriorStar vol hlk (H.exteriorStar vol hkl x) =
      ((-1) ^ (k * l) * H.sesqVolume vol) • x := by
  by_cases h0 : H = 0
  · subst h0
    -- One of the two degrees is positive, so one of the two operators vanishes.
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have : NeZero k := ⟨by have := NeZero.ne (finrank R M); omega⟩
      simp
    · have : NeZero l := ⟨hl.ne'⟩
      simp
  exact hH.exteriorStar_exteriorStar (hH.involutive_of_ne_zero h0) vol hkl hlk x

/-- *The square of the exterior operator on the middle exterior power* (Ichino–Prasanna, Proposition
5.3): over an integral domain, if {lean}`H` is {lean}`σ`-Hermitian and {lean}`L` is its exterior
operator on the middle exterior power {lean}`⋀[R]^k M` of a module of rank $`k + k` with $`k \ne 0`,
then $`L (L x) = (-1)^k \cdot \operatorname{vol}(H) \cdot x`; for $`k = 2` this is
$`L \circ L = \operatorname{vol}(H)`. No assumption on {lean}`σ` is needed. Over a field, by
{name}`LinearMap.sesqVolume_eq_det_div` the volume is $`\det(H(b(i), b(j))) / (\sigma(c) \cdot c)`
for any basis $`b`, with $`c = \operatorname{vol} (b_0 \land \cdots)`. -/
theorem IsExteriorStar.comp_self [IsDomain R] {H : M →ₛₗ[σ] M →ₗ[R] R}
    {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} [NeZero k] {hkk : k + k = finrank R M}
    {L : ⋀[R]^k M →ₛₗ[σ] ⋀[R]^k M} (hL : IsExteriorStar H vol hkk L) (hH : H.IsSymm)
    (x : ⋀[R]^k M) :
    L (L x) = ((-1) ^ k * H.sesqVolume vol) • x := by
  have : NeZero (finrank R M) := ⟨by have := NeZero.ne k; omega⟩
  rw [isExteriorStar_iff_eq.1 hL, hH.exteriorStar_exteriorStar_of_isDomain, pow_mul]
  rcases neg_one_pow_eq_or R k with h | h <;> simp [h]

/-- *The Gram form against the exterior operator*: if {lean}`σ` is involutive and {lean}`H` is
{lean}`σ`-Hermitian, then the Gram form of {lean}`H` on {lean}`⋀[R]^k M` pairs the exterior operator
$`L(x)` of {lean}`x` in {lean}`⋀[R]^l M` with {lean}`y` in {lean}`⋀[R]^k M` to $`(-1)^{k \cdot l}`
times the volume of {lean}`H` times the wedge pairing of {lean}`x` and {lean}`y`. -/
theorem IsSymm.sesqExteriorPower_exteriorStar_apply {H : M →ₛₗ[σ] M →ₗ[R] R}
    (hσ : Function.Involutive σ) (hH : H.IsSymm) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) (hlk : l + k = finrank R M) (x : ⋀[R]^l M) (y : ⋀[R]^k M) :
    H.sesqExteriorPower k (H.exteriorStar vol hkl x) y =
      (-1) ^ (k * l) * H.sesqVolume vol * wedgePairing vol hlk x y := by
  rw [← wedgePairing_exteriorStar_apply H vol hlk, hH.exteriorStar_exteriorStar hσ vol hkl hlk,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- *The exterior operator scales the Gram form by the volume*: if {lean}`σ` is involutive and
{lean}`H` is {lean}`σ`-Hermitian, then for {lean}`x`, {lean}`x'` in {lean}`⋀[R]^l M` the Gram form
of {lean}`H` on {lean}`⋀[R]^k M` pairs $`L(x)` with $`L(x')` to the volume of {lean}`H` times the
Gram form on {lean}`⋀[R]^l M` of {lean}`x'` with {lean}`x`. -/
theorem IsSymm.sesqExteriorPower_exteriorStar_exteriorStar {H : M →ₛₗ[σ] M →ₗ[R] R}
    (hσ : Function.Involutive σ) (hH : H.IsSymm) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) (hlk : l + k = finrank R M) (x x' : ⋀[R]^l M) :
    H.sesqExteriorPower k (H.exteriorStar vol hkl x) (H.exteriorStar vol hkl x') =
      H.sesqVolume vol * H.sesqExteriorPower l x' x := by
  rw [hH.sesqExteriorPower_exteriorStar_apply hσ vol hkl hlk,
    wedgePairing_comm vol hkl hlk, wedgePairing_exteriorStar_apply]
  -- The two signs `(-1) ^ (k * l)` cancel.
  have hsign : ((-1 : R) ^ (k * l)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  linear_combination (H.sesqVolume vol * H.sesqExteriorPower l x' x) * hsign

/-- *Symmetry of the Gram form against the exterior operator* (Ichino–Prasanna, Lemma 5.4): over an
integral domain, if {lean}`H` is {lean}`σ`-Hermitian and {lean}`L` is its exterior operator on the
middle exterior power {lean}`⋀[R]^k M` with $`k \ne 0`, then $`h(L(x), y) = (-1)^k \cdot h(L(y), x)`
for the Gram form $`h` of {lean}`H` on {lean}`⋀[R]^k M`; for $`k = 2` the bilinear form
$`(x, y) \mapsto h(L(x), y)` is symmetric. No assumption on {lean}`σ` is needed. -/
theorem IsExteriorStar.sesqExteriorPower_apply_comm [IsDomain R] {H : M →ₛₗ[σ] M →ₗ[R] R}
    {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} [NeZero k] {hkk : k + k = finrank R M}
    {L : ⋀[R]^k M →ₛₗ[σ] ⋀[R]^k M} (hL : IsExteriorStar H vol hkk L) (hH : H.IsSymm)
    (x y : ⋀[R]^k M) :
    H.sesqExteriorPower k (L x) y = (-1) ^ k * H.sesqExteriorPower k (L y) x := by
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hσ := hH.involutive_of_ne_zero h0
  rw [isExteriorStar_iff_eq.1 hL, hH.sesqExteriorPower_exteriorStar_apply hσ vol hkk hkk,
    hH.sesqExteriorPower_exteriorStar_apply hσ vol hkk hkk, wedgePairing_comm vol hkk hkk x y,
    pow_mul]
  rcases neg_one_pow_eq_or R k with h | h <;> simp only [h] <;> ring

/-- *The exterior operator scales the Gram form by the volume, up to {lean}`σ`* (Ichino–Prasanna,
Lemma 5.4): over an integral domain, if {lean}`H` is {lean}`σ`-Hermitian and {lean}`L` is its
exterior operator on the middle exterior power {lean}`⋀[R]^k M` with $`k \ne 0`, then
$`\sigma(h(L(x), L(y))) = \operatorname{vol}(H) \cdot h(x, y)` for the Gram form $`h` of {lean}`H`
on {lean}`⋀[R]^k M`. No assumption on {lean}`σ` is needed. -/
theorem IsExteriorStar.apply_sesqExteriorPower_apply_apply [IsDomain R]
    {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} [NeZero k]
    {hkk : k + k = finrank R M} {L : ⋀[R]^k M →ₛₗ[σ] ⋀[R]^k M}
    (hL : IsExteriorStar H vol hkk L) (hH : H.IsSymm) (x y : ⋀[R]^k M) :
    σ (H.sesqExteriorPower k (L x) (L y)) = H.sesqVolume vol * H.sesqExteriorPower k x y := by
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hσ := hH.involutive_of_ne_zero h0
  rw [isExteriorStar_iff_eq.1 hL, hH.sesqExteriorPower_exteriorStar_exteriorStar hσ vol hkk hkk,
    map_mul, hH.apply_sesqVolume hσ, (hH.sesqExteriorPower hσ k).eq]

/-- *The first skew-pairing identity* (Ichino–Prasanna, Lemma 5.4): over an integral domain, if
{lean}`H` is {lean}`σ`-Hermitian and {lean}`L` is its exterior operator on the middle exterior power
{lean}`⋀[R]^k M` with $`k \ne 0`, then for every scalar {lean}`i` the form $`b = i \cdot h`, $`h`
the Gram form of {lean}`H` on {lean}`⋀[R]^k M`, satisfies $`b(L(x), y) = (-1)^k \cdot b(L(y), x)`.
For $`k = 2` and a trace-zero {lean}`i` this is the identity $`b(L(x), y) = b(L(y), x)` for the
skew-Hermitian form $`b`. -/
theorem IsExteriorStar.smul_sesqExteriorPower_apply_comm [IsDomain R]
    {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} [NeZero k]
    {hkk : k + k = finrank R M} {L : ⋀[R]^k M →ₛₗ[σ] ⋀[R]^k M}
    (hL : IsExteriorStar H vol hkk L) (hH : H.IsSymm) (i : R) (x y : ⋀[R]^k M) :
    (i • H.sesqExteriorPower k) (L x) y = (-1) ^ k * (i • H.sesqExteriorPower k) (L y) x := by
  simp only [LinearMap.smul_apply, smul_eq_mul, hL.sesqExteriorPower_apply_comm hH x y]
  ring

/-- *The second skew-pairing identity* (Ichino–Prasanna, Lemma 5.4 and Remark 5.5): over an integral
domain, if {lean}`H` is {lean}`σ`-Hermitian, {lean}`L` is its exterior operator on the middle
exterior power {lean}`⋀[R]^k M` with $`k \ne 0`, and {lean}`i` is a trace-zero scalar
({lean}`σ i = -i`), then the form $`b = i \cdot h`, $`h` the Gram form of {lean}`H` on
{lean}`⋀[R]^k M`, satisfies $`\sigma(b(L(x), L(y))) = -(\operatorname{vol}(H) \cdot b(x, y))`. -/
theorem IsExteriorStar.apply_smul_sesqExteriorPower_apply_apply [IsDomain R]
    {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} [NeZero k]
    {hkk : k + k = finrank R M} {L : ⋀[R]^k M →ₛₗ[σ] ⋀[R]^k M}
    (hL : IsExteriorStar H vol hkk L) (hH : H.IsSymm) {i : R} (hi : σ i = -i)
    (x y : ⋀[R]^k M) :
    σ ((i • H.sesqExteriorPower k) (L x) (L y)) =
      -(H.sesqVolume vol * (i • H.sesqExteriorPower k) x y) := by
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hi,
    hL.apply_sesqExteriorPower_apply_apply hH x y]
  ring

end LinearMap
