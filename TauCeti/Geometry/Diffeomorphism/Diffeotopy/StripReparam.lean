/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam
import scripts.DocRoles

set_option doc.verso true

/-!
# Strip reparametrizations along a family form a diffeotopy

Let $`U \subseteq M` be open and $`F` a $`C^n` diffeomorphism of $`M \times M` which, together with
its inverse, preserves the strip leaves over $`U` ({name}`TauCeti.PreservesStripLeaves`). A family
$`\rho t`, $`t \in [0, 1]`, of self-maps of $`M` mapping $`U` into itself, fixing every point
outside a closed subset $`K \subseteq U` and starting at $`\rho 0 = id`, gives a diffeotopy of
$`M \times M` carrying $`F` to its strip reparametrization ({name}`TauCeti.stripReparam`) by
$`\rho t` at time $`t` ({forward}`TauCeti.Diffeotopy.stripReparam`,
{forward}`TauCeti.Diffeotopy.timeSlice_stripReparam_apply`). For a radial map $`\rho` the
straight-line interpolations $`x \mapsto (1 - t) x + t \rho x` in a disc chart are such a family.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.Diffeotopy

open unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {U K : Set M} {ρ : I → M → M}

/-- *Strip reparametrizations along a family form an isotopy.* Let $`U \subseteq M` be open and
{lean}`F` a $`C^n` diffeomorphism of $`M \times M` which, together with its inverse, preserves the
strip leaves over {lean}`U`. Let $`\rho t`, for $`t \in [0, 1]`, be self-maps of {lean}`M` depending
jointly $`C^n`-smoothly on $`t` and the point, each mapping {lean}`U` into itself and fixing every
point outside a closed subset $`K \subseteq U`, with {lean}`ρ 0 = id`. Then the maps
$`\operatorname{stripReparam}(U, \rho(t), F) \circ F^{-1}` form a diffeotopy of $`M \times M`, so
the reparametrization of {lean}`F` by $`\rho t` is the diffeotopy at time $`t` composed with
{lean}`F` ({forward}`TauCeti.Diffeotopy.timeSlice_stripReparam_apply`). -/
noncomputable def stripReparam (F : (M × M) ≃ₘ^n⟮J.prod J, J.prod J⟯ (M × M))
    (hF : PreservesStripLeaves U F) (hF' : PreservesStripLeaves U F.symm) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (hρ : ContMDiff ((𝓡∂ 1).prod J) J n fun q : I × M ↦ ρ q.1 q.2)
    (hρK : ∀ t, ∀ x ∉ K, ρ t x = x) (hρU : ∀ t, MapsTo (ρ t) U U) (hρ₀ : ρ 0 = id) :
    Diffeotopy (J.prod J) n (M × M) where
  toDiffeomorph :=
    { toFun := fun q ↦ (q.1, TauCeti.stripReparam U (ρ q.1) F (F.symm q.2))
      invFun := fun q ↦ (q.1, F (TauCeti.stripReparam U (ρ q.1) F.symm q.2))
      left_inv := fun q ↦ by
        simp only [leftInverse_stripReparam hF' hF (hρU _) F.symm_apply_apply _,
          F.apply_symm_apply]
      right_inv := fun q ↦ by
        simp only [F.symm_apply_apply, leftInverse_stripReparam hF hF' (hρU _) F.apply_symm_apply _]
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contMDiff_stripReparam hU hK hKU hρ hρK F.contMDiff hF).comp
          (contMDiff_fst.prodMk (F.symm.contMDiff.comp contMDiff_snd)))
      contMDiff_invFun := contMDiff_fst.prodMk (F.contMDiff.comp
        ((contMDiff_stripReparam hU hK hKU hρ hρK F.symm.contMDiff hF').comp
          (contMDiff_fst.prodMk contMDiff_snd))) }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    rw [← Diffeomorph.coe_toEquiv, Equiv.coe_fn_mk, hρ₀, stripReparam_id hF, F.apply_symm_apply]

variable (F : (M × M) ≃ₘ^n⟮J.prod J, J.prod J⟯ (M × M)) (hF : PreservesStripLeaves U F)
  (hF' : PreservesStripLeaves U F.symm) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
  (hρ : ContMDiff ((𝓡∂ 1).prod J) J n fun q : I × M ↦ ρ q.1 q.2)
  (hρK : ∀ t, ∀ x ∉ K, ρ t x = x) (hρU : ∀ t, MapsTo (ρ t) U U) (hρ₀ : ρ 0 = id)

@[simp]
theorem stripReparam_apply (p : I × (M × M)) :
    stripReparam F hF hF' hU hK hKU hρ hρK hρU hρ₀ p =
      TauCeti.stripReparam U (ρ p.1) F (F.symm p.2) :=
  (rfl)

/-- The inverse of the underlying diffeomorphism composes {lean}`F` with the reparametrization of
{lean}`F.symm`. -/
@[simp]
theorem stripReparam_toDiffeomorph_symm_apply (p : I × (M × M)) :
    (stripReparam F hF hF' hU hK hKU hρ hρK hρU hρ₀).toDiffeomorph.symm p =
      (p.1, F (TauCeti.stripReparam U (ρ p.1) F.symm p.2)) :=
  (rfl)

/-- The inverse diffeotopy composes {lean}`F` with the reparametrization of {lean}`F.symm`. -/
theorem symm_stripReparam_apply (p : I × (M × M)) :
    (stripReparam F hF hF' hU hK hKU hρ hρK hρU hρ₀).symm p =
      F (TauCeti.stripReparam U (ρ p.1) F.symm p.2) := by
  rw [symm_apply, stripReparam_toDiffeomorph_symm_apply]

/-- The diffeotopy at time {lean}`t` composed with {lean}`F` is the reparametrization of {lean}`F`
by {lean}`ρ t`; in particular it connects {lean}`F`, at time $`0`, to its reparametrization by
{lean}`ρ 1`. -/
theorem timeSlice_stripReparam_apply (t : I) (x : M × M) :
    (stripReparam F hF hF' hU hK hKU hρ hρK hρU hρ₀).timeSlice t (F x) =
      TauCeti.stripReparam U (ρ t) F x := by
  rw [timeSlice_apply, stripReparam_apply, F.symm_apply_apply]

/-- The inverse of the diffeotopy at time {lean}`t` is {lean}`F` composed with the reparametrization
of {lean}`F.symm` by {lean}`ρ t`. -/
theorem symm_timeSlice_stripReparam_apply (t : I) (x : M × M) :
    ((stripReparam F hF hF' hU hK hKU hρ hρK hρU hρ₀).timeSlice t).symm x =
      F (TauCeti.stripReparam U (ρ t) F.symm x) := by
  rw [symm_timeSlice_apply, symm_stripReparam_apply]

end TauCeti.Diffeotopy
