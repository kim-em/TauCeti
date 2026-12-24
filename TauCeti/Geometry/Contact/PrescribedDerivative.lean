/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Contact.Contactomorphism
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact neighbourhood germs with prescribed first-order data

Let $`\alpha` be a one-form on a manifold $`M` and $`\beta` a one-form on a manifold $`N`. This file
shows that a partial diffeomorphism between neighbourhoods of two submanifolds which pulls $`\beta`
back to a positive multiple of $`\alpha` can be built from its first-order data along them, without
any isotropy or compactness assumption.

*Correcting a partial diffeomorphism.* Let $`\Psi` be a partial diffeomorphism from $`M` to $`N`,
and let $`S` be a set of points of its source at which $`\alpha` is contact. Suppose that at every
$`x \in S` the differential of $`\Psi` carries the first-order data of $`\beta` to those of
$`\alpha` up to a positive factor $`c(x)`:

$`\beta(d\Psi(v)) = c(x)\, \alpha(v)` for all $`v`, and
$`d\beta(d\Psi(v), d\Psi(w)) = c(x)\, d\alpha(v, w)` for $`v, w \in \ker \alpha_x`.

Then $`\Psi` can be corrected to a partial diffeomorphism $`\varphi` which agrees with $`\Psi` on
$`S` and pulls $`\beta` back to a positive multiple of $`\alpha` on its source, so that its
differential carries $`\ker \alpha` to $`\ker \beta` and the coorientation given by $`\alpha` to the
one given by $`\beta` ({forward}`PartialDiffeomorph.exists_eqOn_mpullback_eq_smul`). At the points
$`x` of $`S` the multiple is exactly $`c(x)`, so $`\varphi` induces multiplication by $`c` on the
contact lines along $`S`. On the source of $`\Psi` the forms $`\alpha` and $`\Psi^* \beta` agree to
first order on the contact hyperplanes along $`S` up to the factor $`c`
({name}`TauCeti.SmoothForm.coe_mpullback_comp_subtypeVal_apply_eq_smul` and
{name}`TauCeti.SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul`), so relative Gray
stability for such forms
({name}`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_eq_smul`) gives a partial
diffeomorphism $`\Theta` fixing $`S` with $`\Theta^* \Psi^* \beta` a positive multiple of $`\alpha`,
and $`\varphi = \Psi \circ \Theta`. Conversely, if a partial diffeomorphism pulls $`\beta` back to
$`h \alpha` for a pointwise multiplier $`h`, then at each point where $`\alpha` is contact its
differential satisfies the second condition with the factor $`h`
({name}`PartialDiffeomorph.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul`, in
{module}`TauCeti.Geometry.Contact.Contactomorphism`).

*Prescribed first-order data along an embedding.* Let $`i : Q \to M` be a smooth embedding and
$`g : Q \to N` a smooth map inducing the topology of $`Q`, and let $`A q : T_{i q} M \to T_{g q} N`
be linear isomorphisms, smooth in tangent coordinates, extending the differential of $`g` along
$`i`, $`A q \circ d i_q = d g_q`. If $`\alpha` is contact along $`i(Q)` and, for a positive function
$`c` on $`Q`,

$`\beta(A q v) = c q \alpha(v)` for all $`v`, and $`d\beta(A(q)(v), A(q)(w)) = c(q)\, d\alpha(v, w)`
for $`v, w \in \ker \alpha_{i q}`,

then there is a partial diffeomorphism $`\varphi` from a neighbourhood of $`i(Q)` with
$`\varphi \circ i = g` which pulls $`\beta` back to a positive multiple of $`\alpha` on its source,
and to exactly $`c q \cdot \alpha` at $`i(q)`
({forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul`). The data
$`A` are first realized as the differential of a partial diffeomorphism $`\Psi` with
$`\Psi \circ i = g` ({name}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), which is
then corrected as above. The factor $`c` is the identification of the contact lines
$`TM / \ker \alpha` and $`TN / \ker \beta` along the submanifolds read in the trivializations given
by $`\alpha` and $`\beta`, and the second condition says that $`A` is conformally symplectic for the
Levi forms with respect to it. This is the step of the isotropic neighbourhood theorem that turns an
identification of the full first-order data along the submanifolds into a germ of partial
diffeomorphisms pulling $`\beta` back to a positive multiple of $`\alpha`. Neither $`M`, $`N` nor
$`Q` need be compact, and $`i(Q)` need not be isotropic. These conditions are also necessary, with
$`A(q) = d\varphi_{i(q)}`, so for each $`c` they characterize the maps $`g` that extend to such a
$`\varphi` with multiplier $`c(q)` at $`i(q)`
({forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_iff`). The
map $`\varphi` is not claimed to have differential $`A` along $`i(Q)`.

## Main results

* {forward}`PartialDiffeomorph.exists_eqOn_mpullback_eq_smul`: a partial diffeomorphism whose
  differential carries the first-order contact data of $`\beta` to those of $`\alpha` along $`S`, up
  to a positive factor $`c`, agrees on $`S` with a partial diffeomorphism from a neighbourhood of
  $`S` pulling $`\beta` back to a positive multiple of $`\alpha`, which is $`c` along $`S`.
* {forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul`: an
  identification of the first-order contact data along an embedded submanifold, over a map $`g`,
  extends $`g` to a partial diffeomorphism from a neighbourhood of the submanifold pulling $`\beta`
  back to a positive multiple of $`\alpha`, which induces the given factor $`c` on the contact lines
  along the submanifold.
* {forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_iff`: for
  each $`c`, the maps $`g` admitting such an extension are characterized by these first-order data.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability) and Section 2.5 (neighbourhood theorems; the isotropic
  neighbourhood theorem compares two contact structures after identifying their first-order data
  along the submanifold).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold Topology ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {K : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

variable [IsManifold I ∞ M] [IsManifold K ∞ N] {α : TauCeti.SmoothForm I M ℝ 1}
  {β : TauCeti.SmoothForm K N ℝ 1}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

namespace PartialDiffeomorph

open TauCeti

/-- *Correcting a partial diffeomorphism to a conformal pullback.* Let {lean}`Ψ` be a partial
diffeomorphism from {lean}`M` to {lean}`N`, with {lean}`M` finite-dimensional, boundaryless and
Hausdorff, let {lean}`S` be a set of points of its source at which the one-form {lean}`α` is
contact, and let {lean}`c` be positive on {lean}`S`. Suppose that at every $`x \in S` the
differential of {lean}`Ψ` carries the first-order data of the one-form {lean}`β` to $`c(x)` times
those of {lean}`α`: $`\beta(d\Psi(v)) = c(x)\, \alpha(v)` for every tangent vector $`v`, and
$`d\beta(d\Psi(v), d\Psi(w)) = c(x)\, d\alpha(v, w)` for $`v` and $`w` in $`\ker \alpha_x`. Then
there is a partial diffeomorphism $`\varphi` from {lean}`M` to {lean}`N` whose source contains
{lean}`S`, which agrees with {lean}`Ψ` on {lean}`S` and pulls {lean}`β` back to a positive multiple
of {lean}`α` at every point of its source. Neither {lean}`S` nor {lean}`M` need be compact. At every
$`x \in S`, $`\varphi` pulls {lean}`β` back to exactly $`c x \cdot \alpha`, so it induces
multiplication by $`c(x)` on the contact lines, read in the trivializations given by {lean}`α` and
{lean}`β`. -/
theorem exists_eqOn_mpullback_eq_smul (Ψ : PartialDiffeomorph I K M N ∞) {S : Set M}
    (hS : S ⊆ Ψ.source) {c : M → ℝ} (hα : ∀ x ∈ S, IsContactFormAt α.val x)
    (hc : ∀ x ∈ S, 0 < c x)
    (hβ : ∀ x ∈ S, ∀ v : TangentSpace I x,
      β.val (Ψ x) ![mfderiv I K Ψ x v] = c x * α.val x ![v])
    (hdβ : ∀ x ∈ S, ∀ v ∈ RoughForm.ker α.val x, ∀ w ∈ RoughForm.ker α.val x,
      mextDeriv β.val (Ψ x) ![mfderiv I K Ψ x v, mfderiv I K Ψ x w] =
        c x * mextDeriv α.val x ![v, w]) :
    ∃ φ : PartialDiffeomorph I K M N ∞, S ⊆ φ.source ∧ EqOn φ Ψ S ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      ∀ x ∈ S, TauCeti.mpullback I K φ β.val x = c x • α.val x := by
  -- On the source `U` of `Ψ`, compare the restriction `α₀` of `α` with `α₁ = Ψ^* β`.
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hΨU : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : U → M)) :=
    Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property
  set α₀ := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α
  set α₁ := SmoothForm.mpullback _ hΨU β
  obtain ⟨Θ, hsrc, -, hfix, hΘ, hΘS⟩ :=
    SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_eq_smul (α₀ := α₀) (α₁ := α₁)
      (K := Subtype.val ⁻¹' S) (c := c ∘ Subtype.val)
      (fun z hz ↦ (SmoothForm.isContactFormAt_mpullback_subtype_val_iff α z).2 (hα z hz))
      (fun z hz ↦ hc z hz)
      (fun z hz ↦ SmoothForm.coe_mpullback_comp_subtypeVal_apply_eq_smul hΨU (hβ z hz))
      fun z hz _ hv _ hw ↦
        SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul hΨU (hdβ z hz) hv hw
  -- Read `Θ` in `M`, and correct `Ψ` to `φ = Ψ ∘ Θ`.
  obtain ⟨φ, hφS, hφΨ, hφ⟩ :=
    Ψ.exists_eqOn_mpullback_apply_eq_of_opens (by simp) hS Θ hsrc hfix
  -- A multiple of `α₀` on `U` read at `y` is the same multiple of `α` at `y`, since the pullback
  -- of `β` along `Ψ` restricted to `U` is `α₁`.
  have hread {x : M} {y : U} (hφy : TauCeti.mpullback I K φ β.val x =
      TauCeti.mpullback I I Θ (TauCeti.mpullback I K (Ψ ∘ (Subtype.val : U → M)) β.val) y)
      {h : ℝ} (hΘy : TauCeti.mpullback I I Θ α₁.val y = h • α₀.val y) :
      TauCeti.mpullback I K φ β.val x = h • α.val y := by
    rw [hφy, ← SmoothForm.coe_mpullback _ hΨU]
    exact hΘy.trans (congrArg (h • ·) (SmoothForm.coe_mpullback_subtype_val_apply α y))
  refine ⟨φ, hφS, hφΨ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy, rfl, hφy, -⟩ := hφ x hx
    obtain ⟨h, hh, hΘy⟩ := hΘ y hy
    exact ⟨h, hh, hread (hφy β.val) hΘy⟩
  · obtain ⟨y, -, rfl, hφy, -⟩ := hφ x (hφS hx)
    exact hread (hφy β.val) (hΘS y hx)

end PartialDiffeomorph

namespace TauCeti.SmoothEmbedding

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [Nonempty Q]
  [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N]
  [SecondCountableTopology M] [SecondCountableTopology N]

/-- *Contact neighbourhood germs with prescribed first-order data.* Let $`i : Q \to M` be a smooth
embedding of a nonempty manifold and $`g : Q \to N` a smooth map inducing the topology of {lean}`Q`,
where {lean}`Q`, {lean}`M` and {lean}`N` are finite-dimensional, boundaryless, and {lean}`M` and
{lean}`N` are Hausdorff and second countable. Let $`A q : T_{i q} M \to T_{g q} N` be linear
isomorphisms, smooth in tangent coordinates, with $`A q \circ d i_q = d g_q`. Let the one-form
{lean}`α` be contact along $`i(Q)` and let {lean}`c` be a positive function on {lean}`Q` such that
$`\beta(A q v) = c q \alpha(v)` for every tangent vector $`v` at $`i(q)`, and
$`d\beta(A(q)(v), A(q)(w)) = c(q)\, d\alpha(v, w)` for $`v` and $`w` in $`\ker \alpha_{i q}`. Then
there is a partial diffeomorphism $`\varphi` from {lean}`M` to {lean}`N` whose source contains
$`i(Q)`, with $`\varphi \circ i = g`, which pulls {lean}`β` back to a positive multiple of {lean}`α`
at every point of its source, and to exactly $`c q \cdot \alpha` at $`i(q)`. So $`\varphi` induces
multiplication by {lean}`c` on the contact lines along $`i(Q)`, read in the trivializations given by
{lean}`α` and {lean}`β`. No compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul (i : SmoothEmbedding J I ∞ Q M)
    {g : Q → N} (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) {c : Q → ℝ}
    (hα : ∀ q, IsContactFormAt α.val (i q)) (hc : ∀ q, 0 < c q)
    (hAβ : ∀ q (v : TangentSpace I (i q)), β.val (g q) ![A q v] = c q * α.val (i q) ![v])
    (hAdβ : ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), ∀ w ∈ RoughForm.ker α.val (i q),
      mextDeriv β.val (g q) ![A q v, A q w] = c q * mextDeriv α.val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      ∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q) := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  -- The factor `c`, read on the image of `i`.
  have hext (q : Q) : Function.extend i c 1 (i q) = c q :=
    i.isEmbedding.injective.extend_apply c 1 q
  obtain ⟨φ, hφS, hφΨ, hφ, hφc⟩ := Ψ.exists_eqOn_mpullback_eq_smul hsrc
    (c := Function.extend i c 1)
    (by rintro _ ⟨q, rfl⟩; exact hα q) (by rintro _ ⟨q, rfl⟩; rw [hext]; exact hc q)
    (by rintro _ ⟨q, rfl⟩ v; rw [hext]; exact hAβ q v)
    (by rintro _ ⟨q, rfl⟩ v hv w hw; rw [hext]; exact hAdβ q v hv w hw)
  exact ⟨φ, hφS, funext fun q ↦ hφΨ (mem_range_self q), hφ,
    fun q ↦ (hφc (i q) (mem_range_self q)).trans (by rw [hext])⟩

/-- *Contact neighbourhood germs extending a map, characterized.* Along a smooth embedding
$`i : Q \to M` of a nonempty manifold, with the one-form {lean}`α` contact along $`i(Q)`, a map
$`g : Q \to N` extends to a partial diffeomorphism $`\varphi` from a neighbourhood of $`i(Q)`,
$`\varphi \circ i = g`, pulling {lean}`β` back to a positive multiple of {lean}`α` at every point of
its source and to exactly $`c q \cdot \alpha` at $`i(q)`, exactly when {lean}`c` is positive,
{lean}`g` is smooth and induces the topology of {lean}`Q`, and the differential of {lean}`g` extends
along {lean}`i` to linear isomorphisms $`A q : T_{i q} M \to T_{g q} N`, smooth in tangent
coordinates, carrying the first-order data of {lean}`β` to {lean}`c` times those of {lean}`α`:
$`\beta(A q v) = c q \alpha(v)`, and $`d\beta(A(q)(v), A(q)(w)) = c(q)\, d\alpha(v, w)` for $`v` and
$`w` in $`\ker \alpha_{i q}`. For such a $`\varphi`, one may take $`A q = d \varphi_{i q}`. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_iff (i : SmoothEmbedding J I ∞ Q M)
    {g : Q → N} (hα : ∀ q, IsContactFormAt α.val (i q)) {c : Q → ℝ} :
    (∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      ∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q)) ↔
      ContMDiff J K ∞ g ∧ Topology.IsInducing g ∧ (∀ q, 0 < c q) ∧
        ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
          (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
          (∀ q, (A q).IsInvertible) ∧ (∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) ∧
          (∀ q (v : TangentSpace I (i q)), β.val (g q) ![A q v] = c q * α.val (i q) ![v]) ∧
          ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), ∀ w ∈ RoughForm.ker α.val (i q),
            mextDeriv β.val (g q) ![A q v, A q w] = c q * mextDeriv α.val (i q) ![v, w] := by
  refine ⟨fun ⟨φ, hsrc, hφi, hφ, hcφ⟩ ↦ ?_, fun ⟨hg, hgi, hc, A, hA, hAinv, hAi, hAβ, hAdβ⟩ ↦
    i.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul hg hgi hA hAinv hAi hα hc hAβ hAdβ⟩
  subst hφi
  have hiS (q : Q) : i q ∈ φ.source := hsrc (mem_range_self q)
  -- The factor `c q` is the positive multiplier at `i q`, as `α` does not vanish there.
  have hc (q : Q) : 0 < c q := by
    obtain ⟨h, hh, hφq⟩ := hφ (i q) (hiS q)
    rwa [← smul_left_injective ℝ (hα q).ne_zero ((hφq.symm.trans (hcφ q)))]
  -- The differential of `φ` along `i(Q)` as the data `A`.
  obtain ⟨hg, hgi, hA, hAinv, hAi⟩ := (i.exists_partialDiffeomorph_mfderiv_eq_iff
    (g := φ ∘ i) (A := fun q ↦ mfderiv I K φ (i q))).1 ⟨φ, hsrc, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨hg, hgi, hc, fun q ↦ mfderiv I K φ (i q), hA, hAinv, hAi, fun q v ↦ ?_,
    fun q v hv w hw ↦ φ.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul
      (fun y hy ↦ (hφ y hy).imp fun _ h ↦ h.2) (hiS q) (hα q) (hcφ q) hv hw⟩
  rw [Function.comp_apply, ← mpullback_apply_one, hcφ q, _root_.smul_apply,
    smul_eq_mul]

end TauCeti.SmoothEmbedding
