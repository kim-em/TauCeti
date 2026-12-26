/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition

-- Non-public: `TauCeti.DirectSum.restrictSubtypeLinearEquiv` drops the zero summands inside the
-- construction of `TauCeti.schurWeylDecomposition`; no statement here mentions it.
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Algebra.Group.Semiconj
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schur-Weyl decomposition of a tensor power

The symmetric group $`S_d` and the general linear group $`\operatorname{GL}(n, k)` act on the tensor
power $`(k^n)^{\otimes d}` with commuting actions ({name}`TauCeti.permTensorPowerRep`). Over a field
$`k` of characteristic zero, Schur-Weyl duality decomposes it under the product group as

$`\bigoplus_{\mu \vdash d} S^{\mu} \otimes \mathbb{S}^{\mu}(k^n) \cong (k^n)^{\otimes d}`,

where $`S^{\mu}` is the Specht module of $`\mu`, here in its ideal presentation $`k[S_d] c_{\mu}`,
and $`\mathbb{S}^{\mu}(k^n)` is the Weyl module of the shape of $`\mu`
({name}`TauCeti.weylModuleOfShape`), the image of a Young symmetrizer in $`(k^n)^{\otimes|\mu|}`.
This is {forward}`TauCeti.schurWeylEquiv`, an equivalence of representations of
$`S_d \times \operatorname{GL} n k`; the summand $`a \otimes w` goes to $`a \cdot w`, with $`w` read
in $`(k^n)^{\otimes d}` by relabeling its tensor factors.

Two inputs are combined. The decomposition
$`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes c_{\mu} M \cong M` of any finite-dimensional representation
of $`S_d` ({name}`Representation.youngSymmetrizerEquiv`) applies to $`M = (k^n)^{\otimes d}`, and is
$`\operatorname{GL}(n, k)`-equivariant because $`\operatorname{GL}(n, k)` commutes with $`k[S_d]`
and so acts on each image $`c_{\mu} M`. That image is the Weyl module of the shape of $`\mu`, once
the labels $`\operatorname{Fin}(|\mu|)` of the diagram are identified with {forward_lean}`Fin d`
({forward}`TauCeti.map_reindex_weylModuleOfShape`), and relabeling the tensor factors is an
equivalence of representations of $`\operatorname{GL}(n, k)`
({forward}`TauCeti.weylRepOfShapeEquivRange`).

The Weyl modules here are already known to be irreducible when nonzero
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible")}`TauCeti.isIrreducible_weylRepOfShape_iff`),
to vanish exactly for the shapes with more than $`n` rows, and to have the Schur polynomials as
characters, so the decomposition exhibits each irreducible polynomial representation
$`\mathbb{S}^{\mu}(k^n)` with multiplicity $`\dim S^{\mu}`.

Over $`\mathbb{C}` the decomposition is restated with the named objects: the left factors become the
complex Specht modules $`S^{\mu}_{\mathbb{C}}` ({name}`TauCeti.spechtModuleℂ`), through the
identification {name}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` of
$`\mathbb{C}[S_d] c_{\mu}` with $`S^{\mu}_{\mathbb{C}}`, the right factors are the Schur functors
$`\mathbb{S}^{\mu}(\mathbb{C}^n)` ({name}`TauCeti.schurFunctor`), and the summands of the partitions
with more than $`n` parts, whose Schur functors vanish, are dropped. This is
{forward}`TauCeti.schurWeylDecomposition`,

$`(\mathbb{C}^n)^{\otimes d} \cong \bigoplus_{\mu \vdash d,\ \ell(\mu) \le n} S^{\mu}_{\mathbb{C}} \otimes \mathbb{S}^{\mu}(\mathbb{C}^n)`,

an equivalence of representations of $`S_d \times \operatorname{GL} n \mathbb{C}`, indexed by the
subtype {forward_lean}`{μ : Nat.Partition d // μ.parts.card ≤ n}`; the two equivariances are also
stated separately, against {name}`TauCeti.permTensorAction` and {name}`TauCeti.tensorPowerRep`.

## Main definitions

* {forward}`TauCeti.weylRepOfShapeEquivRange`: the Weyl module of the shape of $`\mu` is the image
  of the Young symmetrizer $`c_{\mu}` in $`(k^n)^{\otimes d}`, as representations of
  $`\operatorname{GL}(n, k)`.
* {forward}`TauCeti.schurWeylEquiv`: *the Schur-Weyl decomposition*
  $`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes \mathbb{S}^{\mu}(k^n) \cong (k^n)^{\otimes d}` of
  representations of $`S_d \times \operatorname{GL} n k`.
* {forward}`TauCeti.schurWeylDecomposition`: *the complex Schur-Weyl decomposition*
  $`(\mathbb{C}^n)^{\otimes d} \cong \bigoplus_{\mu \vdash d,\ \ell(\mu) \le n} S^{\mu}_{\mathbb{C}} \otimes \mathbb{S}^{\mu}(\mathbb{C}^n)`
  of representations of $`S_d \times \operatorname{GL} n \mathbb{C}`.

## Main results

* {forward}`TauCeti.map_reindex_weylModuleOfShape`: relabeling the tensor factors carries the Weyl
  module of the shape of $`\mu` onto $`c_{\mu} (k^n)^{\otimes d}`.
* {forward}`TauCeti.schurWeylDecomposition_comp_permTensorAction` and
  {forward}`TauCeti.schurWeylDecomposition_comp_tensorPowerRep`: the complex decomposition
  intertwines the permutation of the tensor factors with the Specht actions, and the diagonal action
  of $`\operatorname{GL} n \mathbb{C}` with the Schur-functor actions.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 6, Theorem 6.3
  and §6.1.
* C. Procesi, _Lie Groups: An Approach through Invariants and Representations_ (2007), Chapter 9.
-/

public section

open Module
open scoped DirectSum TensorProduct

namespace TauCeti

variable (k : Type*) (n d : ℕ)

section CommRing

variable [CommRing k] [Algebra ℚ k]

/-- *The Weyl module of the shape of {lean}`μ` is the image of the Young symmetrizer $`c_{\mu}`*,
after relabeling the tensor factors of $`(k^n)^{\otimes|\mu|}` along
{name}`YoungDiagram.card_ofPartition`. -/
theorem map_reindex_weylModuleOfShape (μ : d.Partition) :
    (weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule.map
        (PiTensorProduct.reindex k (fun _ => Fin n → k)
          (finCongr (YoungDiagram.card_ofPartition μ)) :
            ⨂[k]^(YoungDiagram.ofPartition μ).card (Fin n → k) →ₗ[k] ⨂[k]^d (Fin n → k)) =
      LinearMap.range ((permTensorAction k n d).asAlgebraHom (μ.youngSymmetrizer k)) := by
  rw [weylModuleOfShape_toSubmodule, permTensorActionAlgHom_def,
    map_reindex_range_permTensorAction_asAlgebraHom, Nat.Partition.youngSymmetrizer_def]

/-- *The Weyl module of the shape of {lean}`μ` as the image of $`c_{\mu}`*: relabeling the tensor
factors is an equivalence of representations of $`\operatorname{GL}(n, k)` from
$`\mathbb{S}^{\mu}(k^n)` onto $`c_{\mu} (k^n)^{\otimes d}`. -/
noncomputable def weylRepOfShapeEquivRange (μ : d.Partition) :
    (weylRepOfShape k n (YoungDiagram.ofPartition μ)).Equiv
      ((tensorPowerRep k n d).subrepresentation
        (LinearMap.range ((permTensorAction k n d).asAlgebraHom (μ.youngSymmetrizer k)))
        (range_asAlgebraHom_permTensorAction_le_comap k n d _)) :=
  .mk (((PiTensorProduct.reindex k (fun _ => Fin n → k)
      (finCongr (YoungDiagram.card_ofPartition μ))).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_reindex_weylModuleOfShape k n d μ)))
    fun g => by
      ext x
      -- relabeling the tensor factors commutes with `g^{⊗d}`
      simpa using (PiTensorProduct.map_reindex (fun _ => (g : Matrix (Fin n) (Fin n) k).mulVecLin)
        (finCongr (YoungDiagram.card_ofPartition μ)) (x : ⨂[k]^_ (Fin n → k))).symm

/-- The equivalence {name}`TauCeti.weylRepOfShapeEquivRange` relabels the tensor factors. -/
@[simp]
theorem coe_weylRepOfShapeEquivRange_apply (μ : d.Partition)
    (w : (weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule) :
    (weylRepOfShapeEquivRange k n d μ w : ⨂[k]^d (Fin n → k)) =
      PiTensorProduct.reindex k (fun _ => Fin n → k)
        (finCongr (YoungDiagram.card_ofPartition μ)) w :=
  (rfl)

end CommRing

variable [Field k] [CharZero k]

/-- *The Schur-Weyl decomposition of $`(k^n)^{\otimes d}`.* Over a field of characteristic zero,
$`\bigoplus_{\mu \vdash d} k[S_d] c_{\mu} \otimes \mathbb{S}^{\mu}(k^n) \cong (k^n)^{\otimes d}` as
representations of $`S_d \times \operatorname{GL} n k`, where $`k[S_d] c_{\mu}` is the Specht module
of $`\mu` in its ideal presentation, on which $`S_d` acts by left multiplication, and
$`\mathbb{S}^{\mu}(k^n)` is the Weyl module of the shape of $`\mu`, on which
$`\operatorname{GL}(n, k)` acts. The summand $`a \otimes w` of $`\mu` goes to $`a \cdot w`, with
$`w` read in $`(k^n)^{\otimes d}` by relabeling its tensor factors
({forward}`TauCeti.schurWeylEquiv_lof_tmul`). -/
noncomputable def schurWeylEquiv :
    (Representation.directSum fun μ : d.Partition => Representation.tprod
      ((Representation.ofModule' (k := k) (G := Equiv.Perm (Fin d))
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).comp
          (MonoidHom.fst _ (GL (Fin n) k)))
      ((weylRepOfShape k n (YoungDiagram.ofPartition μ)).comp
          (MonoidHom.snd (Equiv.Perm (Fin d)) _))).Equiv
      (permTensorPowerRep k n d) :=
  .mk ((DirectSum.congrLinearEquiv fun μ => TensorProduct.congr (LinearEquiv.refl k _)
      (weylRepOfShapeEquivRange k n d μ).toLinearEquiv).trans
      (LinearEquiv.ofBijective _ (permTensorAction k n d).youngSymmetrizerEval_bijective))
    fun ⟨σ, g⟩ => by
      refine DirectSum.linearMap_ext k fun μ => TensorProduct.ext' fun a w => ?_
      have h := commute_permTensorActionAlgHom_tensorPowerRep k n d a g
      rw [permTensorActionAlgHom_def] at h
      simp only [LinearMap.coe_comp, Function.comp_apply, Representation.directSum_apply,
        DirectSum.lmap_lof, Representation.tprod_apply, TensorProduct.map_tmul,
        MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, DirectSum.coe_congrLinearEquiv,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, Representation.Equiv.toLinearEquiv_apply,
        Representation.IntertwiningMap.isIntertwining, Representation.subrepresentation_apply,
        LinearMap.coe_restrict_apply,
        Representation.youngSymmetrizerEval_lof_tmul,
        permTensorPowerRep_apply, mul_apply_eq_comp,
        TauCeti.Representation.ofModule'_apply, Submodule.coe_smul, smul_eq_mul, map_mul,
        Representation.asAlgebraHom_single_one]
      rw [h.apply_apply]

/-- The Schur-Weyl decomposition sends $`a \otimes w` in the summand of {lean}`μ` to $`a \cdot w`.
-/
@[simp]
theorem schurWeylEquiv_lof_tmul (μ : d.Partition)
    (a : (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))))
    (w : (weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule) :
    schurWeylEquiv k n d (DirectSum.lof k d.Partition _ μ (a ⊗ₜ w)) =
      (permTensorAction k n d).asAlgebraHom (a : MonoidAlgebra k (Equiv.Perm (Fin d)))
        (PiTensorProduct.reindex k (fun _ => Fin n → k)
          (finCongr (YoungDiagram.card_ofPartition μ)) w) := by
  simp [schurWeylEquiv, DirectSum.coe_congrLinearEquiv]

end TauCeti

namespace TauCeti

variable (n d : ℕ)

section Complex

/-- A summand of {name}`TauCeti.schurWeylEquiv` whose shape has more than {lean}`n` rows is zero,
since its Weyl module is. -/
private theorem subsingleton_span_youngSymmetrizer_tensorProduct_weylModuleOfShape
    {μ : d.Partition} (hμ : n < μ.parts.card) :
    Subsingleton ((Ideal.span {μ.youngSymmetrizer ℂ} :
        Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) ⊗[ℂ]
      (weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule) := by
  have : Subsingleton (weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule := by
    rw [Submodule.subsingleton_iff_eq_bot, (weylModuleOfShape_eq_bot_iff ℂ n _).mpr
      (by rwa [YoungDiagram.colLen_zero_ofPartition]), Subrepresentation.toSubmodule_bot]
  infer_instance

/-- The summand $`\mathbb{C}[S_d] c_{\mu} \otimes \mathbb{S}^{\mu}(\mathbb{C}^n)` of
{name}`TauCeti.schurWeylEquiv` at {lean}`μ`. -/
private abbrev schurWeylSummand (μ : d.Partition) : Type :=
  (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) ⊗[ℂ]
    (weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule

/-- The linear equivalence inverse to {forward}`TauCeti.schurWeylDecomposition`: replace each
complex Specht module by the ideal $`\mathbb{C}[S_d] c_{\mu}`, add the zero summands of the shapes
with more than {lean}`n` rows, and apply {name}`TauCeti.schurWeylEquiv`. -/
private noncomputable def schurWeylDecompositionLinearEquiv :
    (⨁ μ : {μ : d.Partition // μ.parts.card ≤ n},
      (spechtModuleℂ μ.val).V ⊗[ℂ] (schurFunctor n (YoungDiagram.ofPartition μ.val)).V) ≃ₗ[ℂ]
      ⨂[ℂ]^d (Fin n → ℂ) :=
  ((DirectSum.congrLinearEquiv fun μ => TensorProduct.congr
      μ.val.spanYoungSymmetrizerEquivSpechtModuleℂ.symm.toLinearEquiv (LinearEquiv.refl ℂ _)).trans
    (DirectSum.restrictSubtypeLinearEquiv (schurWeylSummand n d) (fun μ => μ.parts.card ≤ n)
      fun _ hμ =>
      subsingleton_span_youngSymmetrizer_tensorProduct_weylModuleOfShape n d
        (lt_of_not_ge hμ)).symm).trans
    (schurWeylEquiv ℂ n d).toLinearEquiv

/-- The linear equivalence {name}`schurWeylDecompositionLinearEquiv` on a pure tensor of a summand.
-/
private theorem schurWeylDecompositionLinearEquiv_lof_tmul
    (μ : {μ : d.Partition // μ.parts.card ≤ n})
    (s : spechtModuleℂ μ.val) (w : schurFunctor n (YoungDiagram.ofPartition μ.val)) :
    schurWeylDecompositionLinearEquiv n d (DirectSum.lof ℂ _ _ μ (s ⊗ₜ w)) =
      schurWeylEquiv ℂ n d (DirectSum.lof ℂ d.Partition _ μ.val
        (μ.val.spanYoungSymmetrizerEquivSpechtModuleℂ.symm s ⊗ₜ w)) := by
  simp [schurWeylDecompositionLinearEquiv, DirectSum.coe_congrLinearEquiv]

/-- The linear equivalence {name}`schurWeylDecompositionLinearEquiv` intertwines the actions of
$`S_d \times \operatorname{GL} n \mathbb{C}`. -/
private theorem schurWeylDecompositionLinearEquiv_comp (σg : Equiv.Perm (Fin d) × GL (Fin n) ℂ) :
    (schurWeylDecompositionLinearEquiv n d).toLinearMap ∘ₗ
        Representation.directSum (fun μ : {μ : d.Partition // μ.parts.card ≤ n} =>
          Representation.tprod ((spechtModuleℂ μ.val).ρ.comp (MonoidHom.fst _ (GL (Fin n) ℂ)))
            ((schurFunctor n (YoungDiagram.ofPartition μ.val)).ρ.comp
              (MonoidHom.snd (Equiv.Perm (Fin d)) _))) σg =
      permTensorPowerRep ℂ n d σg ∘ₗ (schurWeylDecompositionLinearEquiv n d).toLinearMap := by
  obtain ⟨σ, g⟩ := σg
  refine DirectSum.linearMap_ext ℂ fun μ => TensorProduct.ext' fun s w => ?_
  -- move the action of `σ` from the complex Specht module to the ideal `ℂ[S_d] c_μ`
  have he := Representation.IntertwiningMap.isIntertwining _ _
    μ.val.spanYoungSymmetrizerEquivSpechtModuleℂ.symm.toIntertwiningMap σ s
  have hsw := Representation.IntertwiningMap.isIntertwining _ _
    (schurWeylEquiv ℂ n d).toIntertwiningMap (σ, g)
    (DirectSum.lof ℂ d.Partition _ μ.val (μ.val.spanYoungSymmetrizerEquivSpechtModuleℂ.symm s ⊗ₜ w))
  simp only [Representation.Equiv.coe_toIntertwiningMap] at he hsw
  simp only [Representation.directSum_apply, DirectSum.lmap_lof, Representation.tprod_apply,
    TensorProduct.map_tmul, MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd] at hsw
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Representation.directSum_apply,
    DirectSum.lmap_lof, Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd]
  rw [schurWeylDecompositionLinearEquiv_lof_tmul, schurWeylDecompositionLinearEquiv_lof_tmul, he,
    FDRep.of_ρ']
  exact hsw

/-- *The Schur-Weyl decomposition of $`(\mathbb{C}^n)^{\otimes d}` into complex Specht modules and
Schur functors.* As representations of $`S_d \times \operatorname{GL} n \mathbb{C}`,

$`(\mathbb{C}^n)^{\otimes d} \cong \bigoplus_{\mu \vdash d,\ \ell(\mu) \le n} S^{\mu}_{\mathbb{C}} \otimes \mathbb{S}^{\mu}(\mathbb{C}^n)`,

where $`S^{\mu}_{\mathbb{C}}` is the complex Specht module ({name}`TauCeti.spechtModuleℂ`), on which
$`S_d` acts, and $`\mathbb{S}^{\mu}(\mathbb{C}^n)` is the Schur functor
({name}`TauCeti.schurFunctor`), on which $`\operatorname{GL} n \mathbb{C}` acts. The sum runs over
the partitions with at most {lean}`n` parts: the Schur functors of the other shapes vanish. The
inverse sends the summand $`s \otimes w` of $`\mu` to $`a \cdot w`, where
$`a \in \mathbb{C}[S_d] c_{\mu}` corresponds to $`s` under
{name}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` and $`w` is read in
$`(\mathbb{C}^n)^{\otimes d}` by relabeling its tensor factors
({forward}`TauCeti.schurWeylDecomposition_symm_lof_tmul`). Restricting to the two factors of
$`S_d \times \operatorname{GL} n \mathbb{C}` gives the two equivariances separately. -/
noncomputable def schurWeylDecomposition :
    (permTensorPowerRep ℂ n d).Equiv
      (Representation.directSum fun μ : {μ : d.Partition // μ.parts.card ≤ n} =>
        Representation.tprod ((spechtModuleℂ μ.val).ρ.comp (MonoidHom.fst _ (GL (Fin n) ℂ)))
          ((schurFunctor n (YoungDiagram.ofPartition μ.val)).ρ.comp
            (MonoidHom.snd (Equiv.Perm (Fin d)) _))) :=
  .mk (schurWeylDecompositionLinearEquiv n d).symm
    (LinearEquiv.isIntertwining_symm_isIntertwining (schurWeylDecompositionLinearEquiv_comp n d))

/-- The inverse of the decomposition sends $`s \otimes w` in the summand of {lean}`μ` to
$`a \cdot w`, where $`a \in \mathbb{C}[S_d] c_{\mu}` corresponds to {lean}`s` and {lean}`w` is read
in $`(\mathbb{C}^n)^{\otimes d}` by relabeling its tensor factors. -/
@[simp]
theorem schurWeylDecomposition_symm_lof_tmul (μ : {μ : d.Partition // μ.parts.card ≤ n})
    (s : spechtModuleℂ μ.val) (w : schurFunctor n (YoungDiagram.ofPartition μ.val)) :
    (schurWeylDecomposition n d).symm (DirectSum.lof ℂ _ _ μ (s ⊗ₜ w)) =
      (permTensorAction ℂ n d).asAlgebraHom
        (μ.val.spanYoungSymmetrizerEquivSpechtModuleℂ.symm s : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))
        (PiTensorProduct.reindex ℂ (fun _ => Fin n → ℂ)
          (finCongr (YoungDiagram.card_ofPartition μ.val)) w) := by
  rw [schurWeylDecomposition, Representation.Equiv.mk_symm, Representation.Equiv.mk_apply,
    LinearEquiv.symm_symm, schurWeylDecompositionLinearEquiv_lof_tmul, schurWeylEquiv_lof_tmul]

/-- *The decomposition intertwines the symmetric groups*: the permutation of the tensor factors of
$`(\mathbb{C}^n)^{\otimes d}` corresponds to the summand-wise action of $`S_d` on the complex Specht
modules. -/
theorem schurWeylDecomposition_comp_permTensorAction (σ : Equiv.Perm (Fin d)) :
    (schurWeylDecomposition n d).toLinearMap ∘ₗ permTensorAction ℂ n d σ =
      DirectSum.lmap (fun μ : {μ : d.Partition // μ.parts.card ≤ n} =>
          ((spechtModuleℂ μ.val).ρ σ).rTensor (schurFunctor n (YoungDiagram.ofPartition μ.val)).V)
              ∘ₗ
        (schurWeylDecomposition n d).toLinearMap := by
  have h := (schurWeylDecomposition n d).toIntertwiningMap.isIntertwining' (σ, 1)
  rw [permTensorPowerRep_apply, map_one (tensorPowerRep ℂ n d), mul_one] at h
  refine h.trans ?_
  congr 1
  refine DirectSum.linearMap_ext ℂ fun μ => TensorProduct.ext' fun s w => ?_
  simp

/-- *The decomposition intertwines the general linear groups*: the diagonal action of
$`\operatorname{GL} n \mathbb{C}` on $`(\mathbb{C}^n)^{\otimes d}` corresponds to the summand-wise
action on the Schur functors. -/
theorem schurWeylDecomposition_comp_tensorPowerRep (g : GL (Fin n) ℂ) :
    (schurWeylDecomposition n d).toLinearMap ∘ₗ tensorPowerRep ℂ n d g =
      DirectSum.lmap (fun μ : {μ : d.Partition // μ.parts.card ≤ n} =>
          ((schurFunctor n (YoungDiagram.ofPartition μ.val)).ρ g).lTensor
              (spechtModuleℂ μ.val).V) ∘ₗ
        (schurWeylDecomposition n d).toLinearMap := by
  have h := (schurWeylDecomposition n d).toIntertwiningMap.isIntertwining' (1, g)
  rw [permTensorPowerRep_apply, map_one (permTensorAction ℂ n d), one_mul] at h
  refine h.trans ?_
  congr 1
  refine DirectSum.linearMap_ext ℂ fun μ => TensorProduct.ext' fun s w => ?_
  simp

end Complex

end TauCeti
