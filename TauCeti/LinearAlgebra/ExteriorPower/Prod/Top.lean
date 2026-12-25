/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The top exterior power of a product

Let $`M` and $`N` be modules over a commutative ring $`R` whose exterior powers vanish above the
degrees $`p` and $`q`. Then the wedge product $`a \otimes b \mapsto a \land b` is an isomorphism

$`\bigwedge^p M \otimes \bigwedge^q N \simeq \bigwedge^{p + q} (M \times N)`,

because every other summand of the exterior sum comparison
$`\bigwedge^n (M \times N) \simeq \bigoplus_i \bigwedge^i M \otimes \bigwedge^{n-i} N`
({name}`TauCeti.exteriorPower.prodEquivTensor`) vanishes. This applies to finitely generated
projective modules over a domain, in their ranks, whose exterior powers above the rank vanish
({name}`exteriorPower.subsingleton_of_finrank_lt`). For these modules it is the identification
$`\det (M \oplus N) \cong \det M \otimes \det N` of determinant lines.

## Main declarations

* {forward}`TauCeti.exteriorPower.wedgeTensor_bijective`: the wedge product
  $`\bigwedge^p M \otimes \bigwedge^q N \to \bigwedge^{p + q} (M \times N)` is bijective when the
  exterior powers of $`M` and $`N` vanish above the degrees $`p` and $`q`.
* {forward}`TauCeti.exteriorPower.wedgeTensorEquiv`: the wedge product as a linear equivalence.
* {forward}`TauCeti.exteriorPower.wedgeTensorEquivOfFinrank`: the wedge product
  $`\bigwedge^p M \otimes \bigwedge^q N \simeq \bigwedge^{p + q} (M \times N)` for finitely
  generated projective modules over a domain of ranks $`p` and $`q`.
-/

public section

noncomputable section

open scoped DirectSum TensorProduct

namespace TauCeti

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The wedge product $`\bigwedge^p M \otimes \bigwedge^q N \to \bigwedge^n (M \times N)`,
$`p + q = n`, is bijective when the exterior powers of {lean}`M` above degree {lean}`p` and those of
{lean}`N` above degree {lean}`q` vanish. -/
theorem wedgeTensor_bijective {p q n : ℕ} (h : p + q = n)
    (hM : ∀ i, p < i → Subsingleton (⋀[R]^i M)) (hN : ∀ j, q < j → Subsingleton (⋀[R]^j N)) :
    Function.Bijective (wedgeTensor R M N p q n h) := by
  -- `wedgeTensor` is the inclusion of the only nonzero summand of `prodEquivTensor`.
  obtain rfl : q = n - p := by omega
  have hp : p < n + 1 := by omega
  have key : wedgeTensor R M N p (n - p) n h =
      (prodEquivTensor R M N n).symm.toLinearMap ∘ₗ
        DirectSum.lof R (Fin (n + 1)) (fun i ↦ ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N) ⟨p, hp⟩ :=
    LinearMap.ext fun t ↦ (prodEquivTensor_symm_lof n ⟨p, hp⟩ t).symm
  rw [key, LinearMap.coe_comp]
  refine (prodEquivTensor R M N n).symm.bijective.comp ⟨DirectSum.of_injective _, fun y ↦ ?_⟩
  refine ⟨y ⟨p, hp⟩, DirectSum.ext fun j ↦ ?_⟩
  by_cases hj : j = ⟨p, hp⟩
  · subst hj
    exact DirectSum.lof_apply R _ _
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
    have hjp : (j : ℕ) ≠ p := fun h' ↦ hj (Fin.ext h')
    rcases lt_or_gt_of_ne hjp with hlt | hgt
    · have := hN (n - j) (by omega)
      exact Subsingleton.elim _ _
    · have := hM j hgt
      exact Subsingleton.elim _ _

variable (R M N) in
/-- The wedge product $`\bigwedge^p M \otimes \bigwedge^q N \simeq \bigwedge^n (M \times N)`,
$`a \otimes b \mapsto a \land b`, for $`p + q = n`, when the exterior powers of {lean}`M` above
degree {lean}`p` and those of {lean}`N` above degree {lean}`q` vanish. -/
def wedgeTensorEquiv {p q n : ℕ} (h : p + q = n)
    (hM : ∀ i, p < i → Subsingleton (⋀[R]^i M)) (hN : ∀ j, q < j → Subsingleton (⋀[R]^j N)) :
    ⋀[R]^p M ⊗[R] ⋀[R]^q N ≃ₗ[R] ⋀[R]^n (M × N) :=
  .ofBijective (wedgeTensor R M N p q n h) (wedgeTensor_bijective h hM hN)

@[simp]
theorem wedgeTensorEquiv_apply {p q n : ℕ} (h : p + q = n)
    (hM : ∀ i, p < i → Subsingleton (⋀[R]^i M)) (hN : ∀ j, q < j → Subsingleton (⋀[R]^j N))
    (t : ⋀[R]^p M ⊗[R] ⋀[R]^q N) :
    wedgeTensorEquiv R M N h hM hN t = wedgeTensor R M N p q n h t :=
  (rfl)

variable (R M N) in
/-- For finitely generated projective modules {lean}`M` and {lean}`N` over a domain, of ranks
{lean}`p` and {lean}`q`, the wedge product
$`\bigwedge^p M \otimes \bigwedge^q N \simeq \bigwedge^n (M \times N)`, $`n = p + q`: the
identification $`\det M \otimes \det N \cong \det (M \times N)` of the top exterior powers. -/
def wedgeTensorEquivOfFinrank [IsDomain R] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] {p q n : ℕ} (hp : Module.finrank R M = p)
    (hq : Module.finrank R N = q) (h : p + q = n) :
    ⋀[R]^p M ⊗[R] ⋀[R]^q N ≃ₗ[R] ⋀[R]^n (M × N) :=
  wedgeTensorEquiv R M N h (fun _ hi ↦ _root_.exteriorPower.subsingleton_of_finrank_lt (hp ▸ hi))
    (fun _ hj ↦ _root_.exteriorPower.subsingleton_of_finrank_lt (hq ▸ hj))

@[simp]
theorem wedgeTensorEquivOfFinrank_apply [IsDomain R] [Module.Finite R M]
    [Module.Projective R M] [Module.Finite R N] [Module.Projective R N] {p q n : ℕ}
    (hp : Module.finrank R M = p) (hq : Module.finrank R N = q) (h : p + q = n)
    (t : ⋀[R]^p M ⊗[R] ⋀[R]^q N) :
    wedgeTensorEquivOfFinrank R M N hp hq h t = wedgeTensor R M N p q n h t :=
  (rfl)

end exteriorPower

end TauCeti
