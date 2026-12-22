/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral points of a Hopf algebra

Let $`O` be a commutative semiring with an algebra map to a commutative semiring $`K`, and let $`A`
be a Hopf $`O`-algebra. The integral points of $`A` are the image of $`\operatorname{Hom}_O(A, O)`
in the points $`\operatorname{Hom}_K(K \otimes_{O} A, K)` of the base change $`K \otimes_{O} A`
under base change of points along $`O \to K`. When $`O \to K` is injective ({name}`FaithfulSMul` for
$`O` acting on $`K`), a point $`g` of $`K \otimes_{O} A` is integral exactly when its values
$`g (1 \otimes a)` lie in the image of $`O`.

More generally, let $`A` be a bialgebra over $`O` whose base change is identified with a bialgebra
$`H` over $`K` by $`e : K \otimes_{O} A \simeq H`, and let $`B` be an $`O`-subalgebra of a
commutative $`K`-algebra $`L`. The points of $`A` with values in $`B` map injectively to the points
of $`H` with values in $`L`, and a point of $`H` comes from $`B` exactly when its values on the
image of $`A`, or only of generators of $`A`, lie in $`B`. For a model over the $`S`-integers of a
Dedekind domain and $`B` the ring of integers of a completion outside $`S`, these are the local
integral points of the model.

## Main declarations

* {forward}`TauCeti.IntegralModel.integralPoints`: the integral points of a Hopf $`O`-algebra, as a
  subgroup of the points of its base change to $`K`.
* {forward}`TauCeti.IntegralModel.mem_integralPoints_iff_exists`,
  {forward}`TauCeti.IntegralModel.pointsBaseChange_mem_integralPoints`: the integral points are the
  base changes of the points of $`A`.
* {forward}`TauCeti.IntegralModel.integralPoints_le_comap`: integral points are contravariant along
  Hopf maps.
* {forward}`TauCeti.IntegralModel.mem_integralPoints_iff`: the membership criterion when $`O \to K`
  is injective.
* {forward}`TauCeti.IntegralModel.pointsMap`: for a bialgebra $`A` over $`O` with an identification
  $`K \otimes_{O} A \simeq H`, the injective map
  $`\operatorname{Hom}_O(A, B) \to \operatorname{Hom}_K(H, L)` from the points of $`A` with values
  in an $`O`-subalgebra $`B` of a $`K`-algebra $`L` to the points of $`H` with values in $`L`.
* {forward}`TauCeti.IntegralModel.mem_mrange_pointsMap_iff`,
  {forward}`TauCeti.IntegralModel.mem_mrange_pointsMap_iff_of_adjoin_eq_top`: its image consists of
  the points with values in $`B` on the image of $`A`, equivalently on the image of generators of
  $`A`.
-/

public section

open TensorProduct

namespace TauCeti.IntegralModel

section IntegralPoints

variable (O K A : Type*) [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [_root_.HopfAlgebra O A]

/-- The integral points of a Hopf {lean}`O`-algebra {lean}`A`, as a subgroup of the points
$`\operatorname{Hom}_K(K \otimes_{O} A, K)` of its base change to {lean}`K`: the image of
$`\operatorname{Hom}_O(A, O)` under base change of points along $`O \to K`
({name}`AlgHom.pointsBaseChange`). -/
noncomputable def integralPoints : Subgroup (WithConv (K ⊗[O] A →ₐ[K] K)) :=
  (AlgHom.pointsBaseChange (k := O) (A := A) K).range

/-- Unfolding lemma for {name}`IntegralModel.integralPoints`. -/
theorem integralPoints_def :
    integralPoints O K A = (AlgHom.pointsBaseChange (k := O) (A := A) K).range :=
  (rfl)

variable {O K A}

/-- A point of the base change $`K \otimes_{O} A` is integral exactly when it is the base change of
a point of {lean}`A`. -/
theorem mem_integralPoints_iff_exists {g : WithConv (K ⊗[O] A →ₐ[K] K)} :
    g ∈ integralPoints O K A ↔
      ∃ f : WithConv (A →ₐ[O] O), AlgHom.pointsBaseChange (k := O) (A := A) K f = g := by
  rw [integralPoints_def, MonoidHom.mem_range]

/-- The base change of a point of {lean}`A` is an integral point. -/
@[simp]
theorem pointsBaseChange_mem_integralPoints (f : WithConv (A →ₐ[O] O)) :
    AlgHom.pointsBaseChange (k := O) (A := A) K f ∈ integralPoints O K A :=
  ⟨f, rfl⟩

/-- Integral points are contravariant in the Hopf algebra: a Hopf map $`\varphi : A \to A'` sends
the integral points of {lean}`A'` to integral points of {lean}`A` by precomposition with its scalar
extension. -/
theorem integralPoints_le_comap {A' : Type*} [Semiring A'] [_root_.HopfAlgebra O A']
    (φ : A →ₐc[O] A') :
    integralPoints O K A' ≤ (integralPoints O K A).comap
      (BialgHom.mapDomain (A := K)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨BialgHom.mapDomain φ x, (BialgHom.mapDomain_pointsBaseChange K φ x).symm⟩

end IntegralPoints

/-- When $`O \to K` is injective, a point of the base change $`K \otimes_{O} A` is integral exactly
when its values on $`1 \otimes a` lie in the image of {lean}`O` for every $`a \in A`. -/
theorem mem_integralPoints_iff {O K : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K]
    [FaithfulSMul O K] (A : Type*) [Semiring A] [_root_.HopfAlgebra O A]
    (g : WithConv (K ⊗[O] A →ₐ[K] K)) :
    g ∈ integralPoints O K A ↔ ∀ a : A, g (1 ⊗ₜ[O] a) ∈ (algebraMap O K).rangeS := by
  -- Transport `g` along the base-change point equivalence to a `K`-valued point of `A`.
  rw [integralPoints_def, AlgHom.pointsBaseChange_def, MonoidHom.range_comp,
    Subgroup.mem_map_equiv, MonoidHom.mem_range, ← MonoidHom.mem_mrange]
  -- Descend the coefficients of that point along the injective map `O → K`.
  rw [AlgHom.mem_mrange_mapValue_iff (FaithfulSMul.algebraMap_injective O K)]
  simp [Algebra.mem_bot]

section ModelPoints

variable {O K A H L : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [_root_.Bialgebra O A] [Semiring H] [_root_.Bialgebra K H] [CommSemiring L] [Algebra K L]
  [Algebra O L] [IsScalarTower O K L]

/-- The points of an integral model with values in a subalgebra, as points of the generic fibre. Let
{lean}`A` be a bialgebra over {lean}`O`, the coordinate ring of
$`\mathcal{G} = \operatorname{Spec} A`, whose base change is identified by
{lean}`e : K ⊗[O] A ≃ₐc[K] H` with the bialgebra {lean}`H` over {lean}`K` of
$`G = \operatorname{Spec} H`, and let {lean}`B` be an {lean}`O`-subalgebra of a commutative
{lean}`K`-algebra {lean}`L`. A point $`x \in \mathcal{G}(B) = \operatorname{Hom}_O(A, B)` gives the
point of $`G(L) = \operatorname{Hom}_K(H, L)` sending $`e (s \otimes a)` to $`s \cdot x a`. This is
a monoid homomorphism for convolution, injective by {forward}`IntegralModel.pointsMap_injective`;
its image consists of the points of $`G` with values in {lean}`B` on the image of {lean}`A`
({forward}`IntegralModel.mem_mrange_pointsMap_iff`). -/
noncomputable def pointsMap (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L) :
    WithConv (A →ₐ[O] B) →* WithConv (H →ₐ[K] L) :=
  (BialgEquiv.mapDomainMulEquiv (A := L) e).symm.toMonoidHom.comp
    ((AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := A) (R := L)).toMonoidHom.comp
      (AlgHom.mapValue B.val))

/-- A point of the model, mapped to the generic fibre, takes the value {lean}`x a` at the image of
$`1 \otimes a`. -/
@[simp]
theorem pointsMap_apply_one_tmul (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    (x : WithConv (A →ₐ[O] B)) (a : A) :
    pointsMap e B x (e (1 ⊗ₜ[O] a)) = x.ofConv a := by
  simp [pointsMap]

/-- The pullback of a point {lean}`g` of $`G(L)` along {lean}`e` and $`a \mapsto 1 \otimes a`, as an
{lean}`O`-algebra map on the coordinate ring {lean}`A` of the model. -/
private noncomputable def restrictCoord (e : K ⊗[O] A ≃ₐc[K] H) (g : WithConv (H →ₐ[K] L)) :
    A →ₐ[O] L :=
  (((AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := A) (R := L)).symm
    (BialgEquiv.mapDomainMulEquiv (A := L) e g)).ofConv)

private theorem restrictCoord_apply (e : K ⊗[O] A ≃ₐc[K] H) (g : WithConv (H →ₐ[K] L)) (a : A) :
    restrictCoord e g a = g (e (1 ⊗ₜ[O] a)) := by
  simp [restrictCoord]

/-- {name}`IntegralModel.pointsMap` inverts {name}`restrictCoord`: a point {lean}`x` of the model
whose values in {lean}`L` are those of {lean}`restrictCoord e g` is sent to {lean}`g`. -/
private theorem pointsMap_eq_of_mapValue_eq (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    {x : WithConv (A →ₐ[O] B)} {g : WithConv (H →ₐ[K] L)}
    (hx : AlgHom.mapValue B.val x = WithConv.toConv (restrictCoord e g)) :
    pointsMap e B x = g :=
  (MulEquiv.symm_apply_eq _).2 <|
    (MulEquiv.eq_symm_apply (AlgHom.baseChangePointsMulEquiv (k := O) (K := K))).1 hx

/-- The points of an integral model with values in a subalgebra {lean}`B` of {lean}`L` map
injectively to the points of its generic fibre with values in {lean}`L`. -/
theorem pointsMap_injective (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L) :
    Function.Injective (pointsMap e B) :=
  (BialgEquiv.mapDomainMulEquiv (A := L) e).symm.injective.comp <|
    (AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := A) (R := L)).injective.comp <|
      AlgHom.mapValue_injective Subtype.val_injective

/-- A point {lean}`g` of the generic fibre comes from a point of the model with values in {lean}`B`
exactly when its values on the image of a generating family of the coordinate ring {lean}`A` lie in
{lean}`B`. -/
theorem mem_mrange_pointsMap_iff_of_adjoin_eq_top (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    {s : Set A} (hs : Algebra.adjoin O s = ⊤) {g : WithConv (H →ₐ[K] L)} :
    g ∈ MonoidHom.mrange (pointsMap e B) ↔ ∀ a ∈ s, g (e (1 ⊗ₜ[O] a)) ∈ B := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨x, rfl⟩ a _
    simp
  have hlift : restrictCoord e g ∈ Set.range fun x : A →ₐ[O] B ↦ B.val.comp x := by
    rw [AlgHom.range_comp_left_eq_of_adjoin_eq_top B.val Subtype.val_injective
      (a := ((↑) : s → A)) (by simpa using hs)]
    exact fun a ↦ by simpa [restrictCoord_apply] using hg a a.property
  obtain ⟨x, hx⟩ := hlift
  exact ⟨WithConv.toConv x, pointsMap_eq_of_mapValue_eq e B (by simp [hx])⟩

/-- A point {lean}`g` of the generic fibre comes from a point of the model with values in {lean}`B`
exactly when its values on the image of the coordinate ring {lean}`A` of the model lie in {lean}`B`.
-/
theorem mem_mrange_pointsMap_iff (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    {g : WithConv (H →ₐ[K] L)} :
    g ∈ MonoidHom.mrange (pointsMap e B) ↔ ∀ a : A, g (e (1 ⊗ₜ[O] a)) ∈ B := by
  simpa using mem_mrange_pointsMap_iff_of_adjoin_eq_top e B (Algebra.adjoin_univ O A)

end ModelPoints

end TauCeti.IntegralModel
