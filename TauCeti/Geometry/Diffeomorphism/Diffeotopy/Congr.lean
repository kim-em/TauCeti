/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting diffeotopies along a diffeomorphism

A $`C^n` diffeomorphism $`e` from $`M` (with model $`J`) to $`N` (with model $`J'`), possibly
between manifolds modelled on different model spaces $`H` and $`H'` over the same vector space
$`E`, conjugates a diffeotopy $`\varphi_t` of $`M`
into the diffeotopy $`e \circ \varphi_t \circ e^{-1}` of $`N`
({name}`TauCeti.Diffeotopy.transDiffeomorph`). Conjugation commutes with the pointwise product of
diffeotopies ({name}`TauCeti.Diffeotopy.transDiffeomorph_mul`), so it is a group isomorphism
{forward}`Diffeomorph.diffeotopyCongr` of $`e` between the groups of diffeotopies
({name}`TauCeti.Diffeotopy.instGroup`). Its time slices are the conjugated time slices: it
intertwines evaluation at each time with the conjugation isomorphism $`\operatorname{diffCongr}(e)`
of the self-diffeomorphism groups.

The case of interest is the identity of a manifold read in two atlases. For a manifold $`M` charted
on $`\mathbb{R}^{n+1}`, the smooth diffeomorphism
{name (scope := "TauCeti.Geometry.Manifold.ModelTransport.HalfSpace")}`TauCeti.HalfSpaceModel.diffeomorph`
(for $`n`, $`M` and $`k = \infty`) is the identity of $`M` from its atlas to the half-space
atlas, so {forward (full := Diffeomorph.diffeotopyCongr)}`diffeotopyCongr` of it
is a bijection between the diffeotopies of $`M` for the two atlases, under which corresponding
diffeotopies move every point in the same way at every time. In the converse direction,
{name (scope := "TauCeti.Geometry.Manifold.ModelTransport.Interior")}`TauCeti.BoundarylessModel.interiorDiffeomorph`
compares a manifold with corners and empty boundary with its vector-space atlas. Together with
{name}`Diffeomorph.diffCongr` for the self-diffeomorphism groups, this lets smooth isotopies be
moved freely between the two models of a closed surface.

## Main definitions

* {forward}`Diffeomorph.diffeotopyCongr` of $`e`: the group isomorphism
  $`\operatorname{Diffeotopy}(J, n, M) \simeq_{*} \operatorname{Diffeotopy}(J', n, N)` conjugating
  by $`e`.

## Main results

* {forward}`Diffeomorph.diffeotopyCongr_refl`, {forward}`Diffeomorph.diffeotopyCongr_trans` and
  {forward}`Diffeomorph.diffeotopyCongr_symm`: functoriality of the isomorphism.
* {forward}`Diffeomorph.timeSlice_diffeotopyCongr` and {forward}`Diffeomorph.final_diffeotopyCongr`:
  the time slices and the final diffeomorphism of the transported diffeotopy are the conjugates
  $`\operatorname{diffCongr}(e)(\varphi_t)`.
* {forward}`Diffeomorph.timeSliceHom_comp_diffeotopyCongr` and
  {forward}`Diffeomorph.finalHom_comp_diffeotopyCongr`: the same statements as commutative squares
  of group homomorphisms.
-/

public section

noncomputable section

open unitInterval TauCeti
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E H'}
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- *Transport of diffeotopies along a diffeomorphism.* Conjugation by a diffeomorphism
{lean}`e : M ≃ₘ^n⟮J, J'⟯ N`, $`\varphi_t \mapsto e \circ \varphi_t \circ e^{-1}`, is a group
isomorphism between the groups of $`C^n` diffeotopies of {lean}`M` and of {lean}`N` under the
pointwise product. The models {lean}`J` and {lean}`J'` may differ (over the same vector space), so
for the identity of a manifold read in two atlases this compares the diffeotopies for the two
atlases. -/
def diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) : Diffeotopy J n M ≃* Diffeotopy J' n N where
  toFun Φ := Φ.transDiffeomorph e
  invFun Ψ := Ψ.transDiffeomorph e.symm
  left_inv Φ := Diffeotopy.ext fun _ ↦ by simp
  right_inv Ψ := Diffeotopy.ext fun _ ↦ by simp
  map_mul' := Diffeotopy.transDiffeomorph_mul e

/-- The isomorphism {lean}`diffeotopyCongr e` conjugates a diffeotopy by {lean}`e`. -/
@[simp]
theorem diffeotopyCongr_apply (e : M ≃ₘ^n⟮J, J'⟯ N) (Φ : Diffeotopy J n M) :
    diffeotopyCongr e Φ = Φ.transDiffeomorph e :=
  (rfl)

/-- The inverse of {lean}`diffeotopyCongr e` conjugates by {lean}`e.symm`. -/
@[simp]
theorem diffeotopyCongr_symm (e : M ≃ₘ^n⟮J, J'⟯ N) :
    (diffeotopyCongr e).symm = diffeotopyCongr e.symm :=
  (rfl)

/-- Conjugating diffeotopies by the identity diffeomorphism is the identity isomorphism. -/
@[simp]
theorem diffeotopyCongr_refl :
    diffeotopyCongr (Diffeomorph.refl J M n) = MulEquiv.refl (Diffeotopy J n M) := by
  ext Φ : 1
  simp

/-- Transport of diffeotopies is functorial: conjugating by a composite diffeomorphism is the
composite of the conjugating isomorphisms. -/
@[simp]
theorem diffeotopyCongr_trans (e : M ≃ₘ^n⟮J, J'⟯ N) (e' : N ≃ₘ^n⟮J', K⟯ P) :
    diffeotopyCongr (e.trans e') = (diffeotopyCongr e).trans (diffeotopyCongr e') := by
  ext Φ : 1
  simp

/-- *The transported diffeotopy has the conjugated time slices.* The time slice at {lean}`t` of
{lean}`diffeotopyCongr e Φ` is the conjugate $`e \circ \varphi_t \circ e^{-1}` of the time slice of
{lean}`Φ`. -/
theorem timeSlice_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) (Φ : Diffeotopy J n M) (t : I) :
    (diffeotopyCongr e Φ).timeSlice t = diffCongr e (Φ.timeSlice t) :=
  (Φ.timeSlice_transDiffeomorph e t).trans (diffCongr_apply e _).symm

/-- The final diffeomorphism of {lean}`diffeotopyCongr e Φ` is the conjugate by {lean}`e` of the
final diffeomorphism of {lean}`Φ`. -/
theorem final_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) (Φ : Diffeotopy J n M) :
    (diffeotopyCongr e Φ).final = diffCongr e Φ.final :=
  (Φ.final_transDiffeomorph e).trans (diffCongr_apply e _).symm

/-- Naturality of evaluation at a time: transporting diffeotopies along {lean}`e` and then
evaluating at {lean}`t` equals evaluating at {lean}`t` and then conjugating by {lean}`e`. -/
theorem timeSliceHom_comp_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) (t : I) :
    (Diffeotopy.timeSliceHom J' n N t).comp (diffeotopyCongr e).toMonoidHom =
      (diffCongr e).toMonoidHom.comp (Diffeotopy.timeSliceHom J n M t) :=
  MonoidHom.ext fun Φ ↦ by simpa using timeSlice_diffeotopyCongr e Φ t

/-- Naturality of the final diffeomorphism: transporting diffeotopies along {lean}`e` and then
taking the final diffeomorphism equals taking the final diffeomorphism and then conjugating by
{lean}`e`. -/
theorem finalHom_comp_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) :
    (Diffeotopy.finalHom J' n N).comp (diffeotopyCongr e).toMonoidHom =
      (diffCongr e).toMonoidHom.comp (Diffeotopy.finalHom J n M) :=
  MonoidHom.ext fun Φ ↦ by simpa using final_diffeotopyCongr e Φ

end Diffeomorph
