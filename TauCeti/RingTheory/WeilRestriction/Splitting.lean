/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TotallySplit
public import TauCeti.RingTheory.WeilRestriction.Basic
import TauCeti.Algebra.Algebra.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting of a Weil restriction over a splitting field

Let $`K` be a field, $`B` a finite $`K`-algebra, $`C` an arbitrary $`B`-algebra and $`\Omega` a
field containing $`K` such that $`\Omega \otimes_{K} B` is totally split
({name}`Algebra.IsFiniteSplit`). This applies, for example, when $`B` is finite étale and $`\Omega`
is separably closed. The points of the Weil restriction $`\operatorname{Res}_{B/K} C` with values in
$`\Omega` are the $`B`-algebra maps $`C \to B \otimes_{K} \Omega`
({name (full := TauCeti.Algebra.WeilRestriction.homEquiv)}`WeilRestriction.homEquiv`). Over
$`\Omega` the algebra $`B` splits: $`B \otimes_{K} \Omega` is the product of copies of $`\Omega`
indexed by the $`K`-algebra maps $`\tau : B \to \Omega`, through
$`b \otimes \omega \mapsto (\tau(b) \cdot \omega)_{\tau}`. Hence

  $`(\operatorname{Res}_{B/K} C)(\Omega) \simeq \prod_{\tau} C_{\tau}(\Omega)`,

where $`C_{\tau}(\Omega)` is the set of $`\Omega`-points of $`C` for the $`B`-algebra structure on
$`\Omega` given by $`\tau`, that is, of ring maps $`f : C \to \Omega` with
$`f \circ \operatorname{algebraMap}(B, C) = \tau`. This is the statement on $`\Omega`-points that
over $`\Omega` the Weil restriction is the product of the conjugates of $`\operatorname{Spec} C`
along the maps $`\tau : B \to \Omega` of $`K`-algebras. The coordinate-algebra isomorphism is in
{module -checked}`TauCeti.RingTheory.WeilRestriction.BaseChangeSplitting`. An automorphism $`\sigma`
of $`\Omega` over $`K` acts on the points of the Weil restriction by postcomposition and on the
tuples by permuting the factors and applying $`\sigma`. The $`\tau`-component of the image of a
point is $`\sigma` composed with its $`\sigma^{-1} \cdot \tau`-component.

Over a separable closure, this splitting compares a Weil restriction with the product of the
conjugates of $`C`, as needed for the dimension, the reductivity and the character lattices of Weil
restrictions. The instance {name}`Module.Finite` of $`B` over $`K` is the one through which the Weil
restriction is formed.

## Main declarations

* {forward}`TauCeti.Algebra.WeilRestriction.splittingEquiv` applied to K, B, C and Ω: the bijection
  between the $`\Omega`-points of $`\operatorname{Res}_{B/K} C` and the tuples, indexed by the
  $`K`-algebra maps $`\tau : B \to \Omega`, of $`\Omega`-points of $`C` lying over $`\tau`.
* {forward}`TauCeti.Algebra.WeilRestriction.splittingEquiv_apply`: the $`\tau`-component of a point
  $`x` is the point {forward_lean (ns := TauCeti.Algebra.WeilRestriction)}`homEquiv x` of $`C`
  followed by $`b \otimes \omega \mapsto \tau(b) \cdot \omega`.
* {forward}`TauCeti.Algebra.WeilRestriction.productMap_homEquiv_splittingEquiv_symm_apply`: the
  inverse sends a family $`f` to the point whose $`\tau`-component is $`f \tau`.
* {forward}`TauCeti.Algebra.WeilRestriction.splittingEquiv_comp_map`: the splitting is natural in
  $`C`.
* {forward}`TauCeti.Algebra.WeilRestriction.splittingEquiv_algEquiv_comp`: the splitting is
  equivariant for the automorphisms of $`\Omega` over $`K`.

## References

* F. Bruhat, J. Tits, _Groupes réductifs sur un corps local II_, Publ. Math. IHÉS 60 (1984),
  1.5.14–1.5.16, pp. 30–31.
* J. S. Milne, _Algebraic Groups_, Cambridge Stud. Adv. Math. 170 (2017), Lem. 14.39, p. 238.
-/

public section

open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

open TauCeti.Algebra.IsFiniteSplit

variable (K B C Ω : Type*) [Field K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [CommRing C] [Algebra B C] [Field Ω] [Algebra K Ω]
  [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]

/-- *Splitting of a Weil restriction.* For a finite algebra {lean}`B` over a field {lean}`K`, a
{lean}`B`-algebra {lean}`C` and a field {lean}`Ω` over {lean}`K` such that $`\Omega \otimes_{K} B`
is totally split, the {lean}`Ω`-points of the Weil restriction $`\operatorname{Res}_{B/K} C`
correspond to the families, indexed by the {lean}`K`-algebra maps $`\tau : B \to \Omega`, of
{lean}`Ω`-points of {lean}`C` over $`\tau`, that is, of ring maps $`C \to \Omega` extending $`\tau`.
The $`\tau`-component of a point $`x` is {forward_lean}`homEquiv x` followed by
$`b \otimes \omega \mapsto \tau(b) \cdot \omega` ({forward}`splittingEquiv_apply`). -/
noncomputable def splittingEquiv :
    (WeilRestriction K B C →ₐ[K] Ω) ≃
      ((τ : B →ₐ[K] Ω) → {f : C →+* Ω // f.comp (algebraMap B C) = τ}) :=
  (homEquiv K B C Ω).trans <|
    (algHomTensorProductEquivPi K Ω B C Ω).trans <|
      Equiv.piCongrRight fun _ ↦ Equiv.subtypeEquivRight fun _ ↦ by
        rw [_root_.Algebra.algebraMap_self, RingHom.id_comp]

variable {K B C Ω}

/-- The {lean}`τ`-component of {forward_lean}`splittingEquiv x` sends {lean}`c` to the image of
{forward_lean}`homEquiv x c` under $`b \otimes \omega \mapsto \tau(b) \cdot \omega`. -/
@[simp]
theorem splittingEquiv_apply (x : WeilRestriction K B C →ₐ[K] Ω) (τ : B →ₐ[K] Ω) (c : C) :
    (splittingEquiv K B C Ω x τ : C →+* Ω) c =
      Algebra.TensorProduct.productMap τ (AlgHom.id K Ω) (homEquiv K B C Ω x c) := by
  simp [splittingEquiv]

/-- The point of $`\operatorname{Res}_{B/K} C` attached to a family {lean}`f` of points has
{lean}`τ`-component {lean}`f τ`: following {name}`homEquiv` of it by
$`b \otimes \omega \mapsto \tau(b) \cdot \omega` gives {lean}`f τ`. This is not a {tactic}`simp`
lemma, since {tactic}`simp` unfolds {name}`homEquiv` on its left-hand side through
{name}`homEquiv_apply`. -/
theorem productMap_homEquiv_splittingEquiv_symm_apply
    (f : (τ : B →ₐ[K] Ω) → {f : C →+* Ω // f.comp (algebraMap B C) = τ}) (τ : B →ₐ[K] Ω)
    (c : C) :
    Algebra.TensorProduct.productMap τ (AlgHom.id K Ω)
      (homEquiv K B C Ω ((splittingEquiv K B C Ω).symm f) c) = (f τ : C →+* Ω) c := by
  rw [← splittingEquiv_apply, Equiv.apply_symm_apply]

/-- *Naturality of the splitting in {lean}`C`.* The components of the image of a point under the
map of Weil restrictions induced by {lean}`φ : C →ₐ[B] D` are the components of the point composed
with {lean}`φ`. -/
theorem splittingEquiv_comp_map {D : Type*} [CommRing D] [Algebra B D] (φ : C →ₐ[B] D)
    (x : WeilRestriction K B D →ₐ[K] Ω)
    (τ : B →ₐ[K] Ω) :
    (splittingEquiv K B C Ω (x.comp (map K B φ)) τ : C →+* Ω) =
      (splittingEquiv K B D Ω x τ : D →+* Ω).comp φ := by
  ext c
  simp only [RingHom.comp_apply, splittingEquiv_apply, homEquiv_comp_map, AlgHom.comp_apply,
    RingHom.coe_coe]

/-- *Galois equivariance of the splitting.* An automorphism {lean}`σ` of {lean}`Ω` over {lean}`K`
acts on the {lean}`Ω`-points of $`\operatorname{Res}_{B/K} C` by postcomposition. The
{lean}`τ`-component of the image of a point {lean}`x` is {lean}`σ` composed with the
$`\sigma^{-1} \cdot \tau`-component of {lean}`x`. -/
theorem splittingEquiv_algEquiv_comp (σ : Ω ≃ₐ[K] Ω) (x : WeilRestriction K B C →ₐ[K] Ω)
    (τ : B →ₐ[K] Ω) :
    (splittingEquiv K B C Ω ((σ : Ω →ₐ[K] Ω).comp x) τ : C →+* Ω) =
      (σ : Ω →+* Ω).comp (splittingEquiv K B C Ω x (σ⁻¹ • τ)) := by
  simpa only [splittingEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.subtypeEquivRight_apply, homEquiv_comp] using
    algHomTensorProductEquivPi_lTensor σ (homEquiv K B C Ω x) τ

end TauCeti.Algebra.WeilRestriction
