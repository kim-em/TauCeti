/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.MirrorStructure
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.RepresentationTheory.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant maps on the unfolding of a mirror structure

Let $`M` be a mirror structure on $`Q` with values in a group $`G`
({name}`TauCeti.MirrorStructure`), with unfolding $`U = (G \times Q)/\sim`, and let $`\rho` be a
representation of $`G` on a $`k`-module $`W`. The $`G`-equivariant maps $`\Psi : U \to W`,
$`\Psi(g \cdot p) = \rho(g)(\Psi(p))`, are the sections of the bundle $`U \times W` over $`U` that
commute with the diagonal action, the invariants of {name}`Representation.funLeft` for $`\rho`
and $`U` ({name}`Representation.mem_invariants_funLeft_iff`). Since the copy $`Q \times \{1\}`
of $`Q` meets every orbit once, such a map is determined by its restriction
$`\Phi x = \Psi [1, x]` to $`Q`, and the restrictions are exactly the maps $`\Phi : Q \to W` with
$`\rho(\operatorname{reflection}(i), \Phi(x)) = \Phi(x)` for $`x` on the mirror $`i`
({forward}`TauCeti.MirrorStructure.restrictEquiv`). These conditions say that $`\Phi x` is fixed by
the isotropy group $`G_x`
({forward}`TauCeti.MirrorStructure.mem_boundaryFunctions_iff_forall_mem_invariants`), and the values
$`\Psi [1, x]` of the equivariant maps are exactly the $`G_x`-invariant vectors
({forward}`TauCeti.MirrorStructure.map_proj_invariants_funLeft_point_one`).

For a rational billiard table $`Q` with reflection group $`G`, the unfolding is the Katok–Zemlyakov
surface, and the equivariant maps into $`\rho` are the functions on the surface in the symmetry
sector of $`\rho`: by {forward (full := TauCeti.MirrorStructure.restrictEquiv)}`restrictEquiv`, they
are the functions on the table with the reflection conditions $`\rho (\sigma_S) (\Phi x) = \Phi x`
on each side $`S`. For a character $`\chi` with $`\chi (\sigma_S) = -1` and coefficients on which
$`2` is a non-zero-divisor ({name}`IsSMulRegular` for $`W` and $`(2 : k)`, as for real or complex
coefficients), the condition is the Dirichlet condition $`\Phi = 0` on $`S`
({forward}`TauCeti.MirrorStructure.apply_eq_zero_of_mem_boundaryFunctions`); for
$`\chi (\sigma_S) = 1` it is empty. For the permutation representation of $`G` on the functions on
an orbit $`G \cdot \theta` of directions, with stabilizer $`K_{\theta}`, the equivariant maps are
the $`K_{\theta}`-invariant functions $`f` on the surface
($`\Psi p (g \cdot \theta) = f (g^{-1} \cdot p)`). Their restrictions are
$`\Phi x (g \cdot \theta) = f [g^{-1}, x]`, which depends only on $`g \cdot \theta` because $`f` is
$`K_{\theta}`-invariant; for trivial $`K_{\theta}` this is the pullback of $`f` along the unfolding
map $`(x, g \cdot \theta) \mapsto [g^{-1}, x]`, and in general along the induced map into the
quotient of the surface by $`K_{\theta}`. The conditions $`\Phi x (\sigma_S \cdot v) = \Phi x v` on
the side $`S` are the identifications of the billiard phase space. Only the algebraic statements are
proved here: no topology, regularity or norm is put on the functions.

## Main definitions

* $`\operatorname{boundaryFunctions}(M, \rho)`: the maps $`\Phi : Q \to W` whose value at $`x` is
  fixed by $`G_x`.
* $`\operatorname{restrictEquiv}(M, \rho)`: restriction to $`Q \times \{1\}`, a linear equivalence
  from the equivariant maps on the unfolding onto $`\operatorname{boundaryFunctions}(M, \rho)`, with
  inverse $`[g, x] \mapsto \rho(g)(\Phi(x))`.

## Main results

* {forward}`TauCeti.MirrorStructure.mem_boundaryFunctions_iff`: $`\Phi` lies in
  $`\operatorname{boundaryFunctions}(M, \rho)` exactly when
  $`\rho(\operatorname{reflection}(i))(\Phi(x)) = \Phi(x)` for every $`x` on every mirror $`i`.
* {forward}`TauCeti.MirrorStructure.map_proj_invariants_funLeft_point_one`: the values at $`[1, x]`
  of the equivariant maps are the $`G_x`-invariant vectors.
* {forward}`TauCeti.MirrorStructure.apply_eq_zero_of_mem_boundaryFunctions`: where
  {name}`TauCeti.MirrorStructure.reflection` of $`M` at $`i` acts by $`-1` and $`2` is a
  non-zero-divisor on $`W`, every map in $`\operatorname{boundaryFunctions}(M, \rho)` vanishes on
  the mirror $`i`.

## References

* H. Masur, S. Tabachnikov, _Rational billiards and flat structures_, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open MulAction Representation

namespace TauCeti

namespace MirrorStructure

variable {ι Q G : Type*} [Group G] (M : MirrorStructure ι Q G)
  {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W] (ρ : Representation k G W)

/-- The maps $`\Phi : Q \to W` whose value at every $`x` is fixed by the isotropy group $`G_x`; for
a billiard table, the functions with the reflection boundary conditions of the symmetry sector of
{lean}`ρ`. -/
noncomputable def boundaryFunctions : Submodule k (Q → W) :=
  Submodule.pi Set.univ fun x => invariants (ρ.comp (M.isotropy x).subtype)

theorem mem_boundaryFunctions_iff_forall_mem_invariants {Φ : Q → W} :
    Φ ∈ M.boundaryFunctions ρ ↔ ∀ x, Φ x ∈ invariants (ρ.comp (M.isotropy x).subtype) := by
  simp [boundaryFunctions, Submodule.mem_pi]

/-- The condition that $`\Phi x` be fixed by $`G_x` only needs to be checked on the generators:
{lean}`Φ` lies in {lean}`M.boundaryFunctions ρ` exactly when
$`\rho(\operatorname{reflection}(i))(\Phi(x)) = \Phi(x)` for every point $`x` of every mirror $`i`.
-/
@[simp]
theorem mem_boundaryFunctions_iff {Φ : Q → W} :
    Φ ∈ M.boundaryFunctions ρ ↔ ∀ i, ∀ x ∈ M.mirror i, ρ (M.reflection i) (Φ x) = Φ x := by
  simp only [mem_boundaryFunctions_iff_forall_mem_invariants, mem_invariants_comp_subtype_iff,
    isotropy_le_iff, mem_stabilizer]
  exact forall_comm

/-- The equivariant extension $`[g, x] \mapsto \rho(g)(\Phi(x))` of a map in
{lean}`M.boundaryFunctions ρ`. -/
private def extend (Φ : M.boundaryFunctions ρ) : M.Unfolding → W :=
  Quotient.lift (s := M.setoid) (fun a => ρ a.1 ((Φ : Q → W) a.2)) fun a b hab => by
    obtain ⟨g, x⟩ := a
    obtain ⟨h, y⟩ := b
    obtain ⟨rfl, hgh⟩ := M.setoid_iff.1 hab
    have hΦ := mem_invariants_comp_subtype_iff.1
      ((M.mem_boundaryFunctions_iff_forall_mem_invariants ρ).1 Φ.property x) hgh
    dsimp only
    conv_lhs => rw [← mem_stabilizer.1 hΦ]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

private theorem extend_point (Φ : M.boundaryFunctions ρ) (g : G) (x : Q) :
    extend M ρ Φ (M.point g x) = ρ g ((Φ : Q → W) x) := by
  rw [← M.mk_eq_point (g, x)]
  rfl

/-- Restriction to the copy $`Q \times \{1\}` is a linear equivalence from the equivariant maps on
the unfolding onto the maps $`\Phi : Q \to W` with $`\Phi x` fixed by $`G_x`; the inverse extends
$`\Phi` to $`[g, x] \mapsto \rho(g)(\Phi(x))`. -/
def restrictEquiv : (ρ.funLeft M.Unfolding).invariants ≃ₗ[k] M.boundaryFunctions ρ where
  toFun Ψ := ⟨fun x => (Ψ : M.Unfolding → W) (M.point 1 x),
    (M.mem_boundaryFunctions_iff_forall_mem_invariants ρ).2 fun x =>
      mem_invariants_comp_subtype_iff.2
        (M.stabilizer_point_one x ▸ stabilizer_le_stabilizer_apply ρ Ψ.property _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Φ := ⟨extend M ρ Φ, (mem_invariants_funLeft_iff ρ).2 fun h p => by
    induction p using Unfolding.induction_on with | point g x => ?_
    rw [smul_point, extend_point, extend_point, map_mul, mul_apply_eq_comp]⟩
  left_inv Ψ := Subtype.ext <| funext fun p => by
    induction p using Unfolding.induction_on with | point g x => ?_
    dsimp only
    rw [extend_point, ← (mem_invariants_funLeft_iff ρ).1 Ψ.property, smul_point, mul_one]
  right_inv Φ := Subtype.ext <| funext fun x => by
    dsimp only
    rw [extend_point, map_one, one_apply_eq_self]

@[simp]
theorem restrictEquiv_apply (Ψ : (ρ.funLeft M.Unfolding).invariants) (x : Q) :
    (M.restrictEquiv ρ Ψ : Q → W) x = (Ψ : M.Unfolding → W) (M.point 1 x) :=
  (rfl)

@[simp]
theorem restrictEquiv_symm_apply_point (Φ : M.boundaryFunctions ρ) (g : G) (x : Q) :
    ((M.restrictEquiv ρ).symm Φ : M.Unfolding → W) (M.point g x) = ρ g ((Φ : Q → W) x) :=
  extend_point M ρ Φ g x

/-- The values at $`[1, x]` of the equivariant maps on the unfolding are exactly the vectors
fixed by the isotropy group $`G_x`. -/
theorem map_proj_invariants_funLeft_point_one (x : Q) :
    (ρ.funLeft M.Unfolding).invariants.map (LinearMap.proj (M.point 1 x)) =
      invariants (ρ.comp (M.isotropy x).subtype) := by
  rw [map_proj_invariants_funLeft, stabilizer_point_one]

/-- If the reflection of the mirror {lean}`i` acts by $`-1`, as for a character $`\chi` with
$`\chi(\operatorname{reflection}(i)) = -1`, and $`2` is a non-zero-divisor on {lean}`W`, then every
map in {lean}`M.boundaryFunctions ρ` vanishes on the mirror {lean}`i`: the Dirichlet condition. -/
theorem apply_eq_zero_of_mem_boundaryFunctions {Φ : Q → W} (hΦ : Φ ∈ M.boundaryFunctions ρ)
    {i : ι} (hi : ∀ w, ρ (M.reflection i) w = -w) (h2 : IsSMulRegular W (2 : k)) {x : Q}
    (hx : x ∈ M.mirror i) : Φ x = 0 := by
  have h := (M.mem_boundaryFunctions_iff ρ).1 hΦ i x hx
  rw [hi] at h
  refine h2 ?_
  simpa only [two_smul, smul_zero] using neg_eq_iff_add_eq_zero.1 h

end MirrorStructure

end TauCeti
