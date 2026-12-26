/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.CharTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.ChangeOfGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast
public import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the Evens norm in the group

Let $`\varphi : H \to G` be a continuous homomorphism, let $`U \le G` and $`V \le H` be compact open
subgroups of finite index such that $`\varphi` restricts to $`\psi : V \to U`, and suppose that
$`\varphi` induces a bijection $`e : H / V \simeq G / U` of coset spaces. Then the Evens norm
commutes with pulling back:
```
φ^* (N_U^G x) = N_V^H (ψ^* x)      in H^{l n}(H, 𝔽₂),   l = [G : U] = [H : V],
```
for every $`x \in H^n(U, \mathbb{F}_2)` ({forward}`OpenSubgroup.trivialF2Map_evensNorm`). The main
case is inflation: for a normal subgroup $`N \le U`, the quotient map $`G \to G / N` identifies
$`G / U` with the cosets of the image of $`U`, so inflating the norm from $`G / N` is the norm of
the inflated class ({forward}`OpenSubgroup.trivialF2Map_quotientMkContinuousMonoidHom_evensNorm`).
No closedness of $`N` is needed.

The same holds for the norm in characteristic two with coefficients in a discrete commutative ring
({forward}`OpenSubgroup.map_evensNormCharTwo`): for a discrete commutative $`G`-ring $`A` and a
discrete commutative $`H`-ring $`B`, both with $`2 = 0`, and a ring homomorphism $`f : A \to B` with
$`f(\varphi(h) \cdot a) = h \cdot f(a)`, pulling back along $`(\varphi, f)` commutes with the norm.
Here the actions are arbitrary; for $`\varphi` the identity this is naturality in the coefficient
ring.

Both norms push the class of the diagonal tensor $`z \otimes \cdots \otimes z` of a cocycle forward
along a multiplication of the tensor factors. The class of the diagonal tensor is natural in the
group ({name}`TauCeti.map_smoothTensorInducedDiagonalClass`), along the comparison of the
tensor-induced coefficients that relabels the factors along $`e`
({name}`TauCeti.smoothTensorInducedPairHom`). What remains is that this comparison lies over the
pullback of the coefficients: for $`\mathbb{F}_2` because both identifications with the trivial
coefficients multiply the factors, and for $`A` because $`f` carries Evens's twisted product
$`\prod_x t(x) \cdot a(x)` along the image transversal to the twisted product along the original
one.

## Main results

* {forward}`OpenSubgroup.trivialF2Map_evensNorm`: the Evens norm is natural in the group.
* {forward}`OpenSubgroup.trivialF2Map_quotientMkContinuousMonoidHom_evensNorm`: the Evens norm
  commutes with inflation.
* {forward}`OpenSubgroup.map_evensNormCharTwo`: the Evens norm in characteristic two is natural in
  the group and in the coefficient ring.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_,
  Trans. Amer. Math. Soc. *108* (1963), Sections 2–5 and §6, Proposition 3.
-/

public section

namespace OpenSubgroup

open TauCeti CategoryTheory

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- tensor induction is formed with.
attribute [local instance 1100] DiscreteRep.module

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : OpenSubgroup G}

section Pullback

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : OpenSubgroup H}
  (φ : H →ₜ* G) (ψ : V.toSubgroup →ₜ* U.toSubgroup) (hψ : ∀ v, (ψ v : G) = φ v)
  {e : H ⧸ V.toSubgroup ≃ G ⧸ U.toSubgroup} (he : ∀ h : H, e h = (φ h : G ⧸ U.toSubgroup))
  (s : V.toSubgroup.LeftTransversal)

/-- The trivial $`\mathbb{F}_2` coefficients, as a smooth discrete representation. -/
private noncomputable abbrev coeffs (K : Type u) [Group K] [TopologicalSpace K] :
    SmoothDiscreteTopRep.{0, u, u} ℤ K :=
  ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- Pulling back the trivial coefficients along {lean}`ψ` does not change the underlying element of
$`\mathbb{F}_2`. -/
private theorem trivialF2Equiv_eqToHom_apply (a : (trivialF2 U.toSubgroup).V) :
    trivialF2Equiv V.toSubgroup
        ((eqToHom (res_trivialF2_hom (ψ : V.toSubgroup →* U.toSubgroup))).hom a) =
      trivialF2Equiv U.toSubgroup a :=
  (congrArg (trivialF2Equiv V.toSubgroup) (TopRep.eqToHom_hom_apply
    (res_trivialF2_hom (ψ : V.toSubgroup →* U.toSubgroup)) a)).trans
    (trivialF2Equiv_cast U.toSubgroup _ a)

variable [U.toSubgroup.FiniteIndex] [V.toSubgroup.FiniteIndex]

/-- The comparison of the tensor-induced coefficients lies over the identity of $`\mathbb{F}_2`:
both identifications with the trivial coefficients multiply the tensor factors, and relabelling the
factors along {lean}`e` does not change their product. -/
private theorem coeffComparison_trivialF2Iso :
    (TopRep.resFunctor (φ : H →* G)).map
        (smoothTensorInducedTrivialF2Iso G U.toSubgroup U.isOpen'
          (s.map (φ : H →* G) e he)).hom.hom ≫
      eqToHom (res_trivialF2_hom (φ : H →* G)) =
    smoothTensorInducedPairHom U.isOpen' V.isOpen' φ hψ he s
        (ofSmoothDiscretePair (X := coeffs U.toSubgroup) (Y := coeffs V.toSubgroup)
          (eqToHom (res_trivialF2_hom (ψ : V.toSubgroup →* U.toSubgroup)))) ≫
      (smoothTensorInducedTrivialF2Iso H V.toSubgroup V.isOpen' s).hom.hom := by
  classical
  -- Instance search would pick `AddCommGroup.toIntModule` on the target carrier, which is not
  -- the module structure of the topological representation.
  let : Module ℤ (trivialF2 H).V := TopRep.hV2 _
  refine res_tensorInduced_hom_ext U.isOpen' φ fun m ↦ ?_
  -- Composition in `TopRep` evaluates to composition of the underlying maps.
  change (eqToHom (res_trivialF2_hom (φ : H →* G))).hom
      ((smoothTensorInducedTrivialF2Iso G U.toSubgroup U.isOpen'
        (s.map (φ : H →* G) e he)).hom.hom.hom (PiTensorProduct.tprod ℤ m)) =
    (smoothTensorInducedTrivialF2Iso H V.toSubgroup V.isOpen' s).hom.hom.hom
      ((smoothTensorInducedPairHom U.isOpen' V.isOpen' φ hψ he s
        (ofSmoothDiscretePair (X := coeffs U.toSubgroup) (Y := coeffs V.toSubgroup)
          (eqToHom (res_trivialF2_hom (ψ : V.toSubgroup →* U.toSubgroup))))).hom
        (PiTensorProduct.tprod ℤ m))
  apply (trivialF2Equiv H).injective
  refine ((congrArg (trivialF2Equiv H) (TopRep.eqToHom_hom_apply
    (res_trivialF2_hom (φ : H →* G)) _)).trans (trivialF2Equiv_cast G _ _)).trans ?_
  -- Both identifications multiply the factors.
  rw [smoothTensorInducedPairHom_hom_apply_tprod,
    smoothTensorInducedTrivialF2Iso_hom_apply_piTensorProduct_tprod,
    smoothTensorInducedTrivialF2Iso_hom_apply_piTensorProduct_tprod]
  -- The identification of the coefficients of `G` multiplies over its own enumeration of the
  -- cosets, which `convert` identifies with ours.
  convert (Fintype.prod_equiv e
    (fun j ↦ trivialF2Equiv V.toSubgroup
      (ofSmoothDiscretePair (X := coeffs U.toSubgroup) (Y := coeffs V.toSubgroup)
        (eqToHom (res_trivialF2_hom (ψ : V.toSubgroup →* U.toSubgroup))) (m (e j))))
    (fun i ↦ trivialF2Equiv U.toSubgroup (m i))
    fun j ↦ (congrArg _ (ofSmoothDiscretePair_apply _ _)).trans
      (trivialF2Equiv_eqToHom_apply ψ (m (e j)))).symm using 3

variable [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]
  [CompactSpace V.toSubgroup] [Fintype (H ⧸ V.toSubgroup)]

/-- The common step of both norm naturality laws. Let {lean}`P` and {lean}`Q` push the
tensor-induced coefficients forward to coefficients {lean}`M` and {lean}`N`, compatibly with a
pullback $`f : \operatorname{Res}_{\varphi} M \longrightarrow N` and the comparison of the
tensor-induced coefficients along {lean}`F`. Then pulling back along {lean}`f` the pushed-forward
norm of an included cocycle {lean}`z` gives the pushed-forward norm of the inclusion of its pullback
along {lean}`F`, after transporting the degree $`[H : V] n` to $`[G : U] n`. -/
private theorem map_coeffMap_smoothTensorInducedDiagonalClass
    {X : SmoothDiscreteTopRep.{0, u, u} ℤ U.toSubgroup}
    {Y : SmoothDiscreteTopRep.{0, u, u} ℤ V.toSubgroup}
    (F : TopRep.res (ψ : V.toSubgroup →* U.toSubgroup) X.obj ⟶ Y.obj)
    (hX : ∀ a : X.obj.V, a + a = 0) (hY : ∀ b : Y.obj.V, b + b = 0)
    {M : TopRep.{u} ℤ G} {N : TopRep.{u} ℤ H}
    (P : ((toSmoothDiscrete ℤ G).obj (DiscreteRep.tensorInduced U.toSubgroup U.isOpen'
      (s.map (φ : H →* G) e he) ((ofSmoothDiscrete ℤ U.toSubgroup).obj X))).obj ⟶ M)
    (Q : ((toSmoothDiscrete ℤ H).obj (DiscreteRep.tensorInduced V.toSubgroup V.isOpen' s
      ((ofSmoothDiscrete ℤ V.toSubgroup).obj Y))).obj ⟶ N)
    (f : TopRep.res (φ : H →* G) M ⟶ N)
    (hsq : (TopRep.resFunctor (φ : H →* G)).map P ≫ f =
      smoothTensorInducedPairHom U.isOpen' V.isOpen' φ hψ he s (ofSmoothDiscretePair F) ≫ Q)
    {n : ℕ} (z : (TopRep.homogeneousCochains X.obj).X n)
    (hz : ((TopRep.homogeneousCochains X.obj).d n (n + 1)).hom z = 0) :
    _root_.ContinuousCohomology.resMap φ f (Fintype.card (G ⧸ U.toSubgroup) * n)
        (ContinuousCohomology.coeffMap P (Fintype.card (G ⧸ U.toSubgroup) * n)
          (smoothTensorInducedDiagonalClass.{0, u, u} U.toSubgroup U.isOpen'
            (s.map (φ : H →* G) e he) X hX (X.obj.cochainToGradedResolution n z)
            (X.obj.cochainToGradedResolution_mem n z)
            (X.obj.cochainToGradedResolution_invariant n z)
            (by rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution, hz,
              map_zero]))) =
      (ContinuousCohomology.degreeCast N (by rw [Fintype.card_congr e])).hom
        (ContinuousCohomology.coeffMap Q (Fintype.card (H ⧸ V.toSubgroup) * n)
          (smoothTensorInducedDiagonalClass.{0, u, u} V.toSubgroup V.isOpen' s Y hY
            (Y.obj.cochainToGradedResolution n
              (((_root_.ContinuousCohomology.cochainsResMap ψ F).f n).hom z))
            (Y.obj.cochainToGradedResolution_mem n _)
            (Y.obj.cochainToGradedResolution_invariant n _)
            (by rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution,
              ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm,
              ConcreteCategory.comp_apply, hz, map_zero, map_zero]))) := by
  -- Pulling back along `φ` commutes with pushing the tensor-induced coefficients forward.
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans <|
    (ConcreteCategory.congr_hom
      (TauCeti.ContinuousCohomology.map_comp_coeffMap φ _ f P Q hsq _).symm _).trans
      ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  -- The norm of a cocycle is natural in the group.
  rw [map_smoothTensorInducedDiagonalClass.{0, u, u} U.isOpen' V.isOpen' φ hψ he s F hX hY]
  -- Move the push-forward past the degree transport.
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans <|
    (ConcreteCategory.congr_hom (ContinuousCohomology.degreeCast_naturality
      (fun k ↦ ContinuousCohomology.coeffMap Q k) (by rw [Fintype.card_congr e])).symm _).trans
      ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  -- Pulling back the included cocycle is including the pulled-back cocycle.
  simp only [TopRep.gradedResolutionMap_cochainToGradedResolution]

include hψ he in
/-- *Naturality of the Evens norm.* Let $`\varphi : H \to G` be a continuous homomorphism
restricting to $`\psi : V \to U` on compact open subgroups of finite index, and inducing a bijection
$`e : H / V \simeq G / U`. Then pulling back the norm $`N_U^G x` along {lean}`φ` gives the norm of
the pullback of {lean}`x` along {lean}`ψ`: $`\varphi^* (N_U^G x) = N_V^H (\psi^* x)`, after
transporting the degree $`[H : V] n` to $`[G : U] n`. -/
theorem trivialF2Map_evensNorm {n : ℕ} (x : continuousCohomology n (trivialF2 U.toSubgroup)) :
    trivialF2Map φ (Fintype.card (G ⧸ U.toSubgroup) * n) (U.evensNorm x) =
      (ContinuousCohomology.degreeCast (trivialF2 H)
        (by rw [Fintype.card_congr e])).hom (V.evensNorm (trivialF2Map ψ n x)) := by
  classical
  obtain ⟨z, hz, rfl⟩ := TopRep.exists_cochainClass_eq x
  let s : V.toSubgroup.LeftTransversal := default
  rw [evensNorm_cochainClass U (s.map (φ : H →* G) e he), trivialF2Map_def ψ,
    TauCeti.ContinuousCohomology.map_cochainClass, evensNorm_cochainClass V s,
    tensorNormCocycleClass_def, tensorNormCocycleClass_def, trivialF2Map_def]
  exact map_coeffMap_smoothTensorInducedDiagonalClass φ ψ hψ he s
    (X := coeffs U.toSubgroup) (Y := coeffs V.toSubgroup) _ (trivialF2_add_self U.toSubgroup)
    (trivialF2_add_self V.toSubgroup) _ _ _ (coeffComparison_trivialF2Iso φ ψ hψ he s) z hz

section CharTwo

variable (A : Type u) [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  [MulSemiringAction G A] [ContinuousSMul G A] (hA : ∀ a : A, a + a = 0)
  (B : Type u) [CommRing B] [TopologicalSpace B] [DiscreteTopology B]
  [MulSemiringAction H B] [ContinuousSMul H B] (hB : ∀ b : B, b + b = 0)
  {f : A →+* B} (hf : ∀ (h : H) (a : A), f (φ h • a) = h • f a)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul G A] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]
  [U.toSubgroup.FiniteIndex] [V.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup]
  [CompactSpace V.toSubgroup] [Fintype (G ⧸ U.toSubgroup)] [Fintype (H ⧸ V.toSubgroup)] in
include hψ hf in
/-- {lean}`f` is equivariant along the restriction {lean}`ψ` of {lean}`φ`. -/
private theorem map_smul_restrict (v : V.toSubgroup) (a : A) : f (ψ v • a) = v • f a :=
  (congrArg f (congrArg (· • a) (hψ v))).trans (hf v a)

omit [CompactSpace U.toSubgroup] [CompactSpace V.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]
  [Fintype (H ⧸ V.toSubgroup)] in
/-- Evens's twisted multiplication commutes with the comparisons of the tensor-induced coefficients
along {lean}`φ` and along {lean}`f`: relabelling the tensor factors along {lean}`e` and applying
{lean}`f` to each turns the product $`\prod_x t(x) \cdot a(x)` along the image transversal into
$`\prod_y s(y) \cdot f(a(e(y)))`. -/
private theorem coeffComparison_smoothTensorInducedMulHom :
    (TopRep.resFunctor (φ : H →* G)).map
        (smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' A
          (s.map (φ : H →* G) e he)).hom ≫
      ofDiscreteModulePair (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf =
    smoothTensorInducedPairHom U.isOpen' V.isOpen' φ hψ he s
        (ofSmoothDiscretePair
          (X := SmoothDiscreteTopRep.of ℤ U.toSubgroup A)
          (Y := SmoothDiscreteTopRep.of ℤ V.toSubgroup B)
          (ofDiscreteModulePair (ψ : V.toSubgroup →* U.toSubgroup)
            f.toAddMonoidHom.toIntLinearMap (map_smul_restrict φ ψ hψ A B hf))) ≫
      (smoothTensorInducedMulHom.{0, u, 0} V.toSubgroup V.isOpen' B s).hom := by
  classical
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let : Fintype (H ⧸ V.toSubgroup) := Fintype.ofFinite _
  refine res_tensorInduced_hom_ext U.isOpen' φ fun m ↦ ?_
  -- Composition in `TopRep` evaluates to composition of the underlying maps.
  change (ofDiscreteModulePair (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf).hom
      ((smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' A
        (s.map (φ : H →* G) e he)).hom.hom (PiTensorProduct.tprod ℤ m)) =
    (smoothTensorInducedMulHom.{0, u, 0} V.toSubgroup V.isOpen' B s).hom.hom
      ((smoothTensorInducedPairHom U.isOpen' V.isOpen' φ hψ he s
        (ofSmoothDiscretePair (X := SmoothDiscreteTopRep.of ℤ U.toSubgroup A)
          (Y := SmoothDiscreteTopRep.of ℤ V.toSubgroup B)
          (ofDiscreteModulePair (ψ : V.toSubgroup →* U.toSubgroup)
            f.toAddMonoidHom.toIntLinearMap (map_smul_restrict φ ψ hψ A B hf)))).hom
        (PiTensorProduct.tprod ℤ m))
  -- The equivariance hypotheses are stated for `f`, and the pairs for its linear map, so the
  -- goal is type-correct only up to unfolding and the evaluation rules are applied as terms.
  refine (ofDiscreteModulePair_hom_apply _ _ _ _).trans <|
    (congrArg f (smoothTensorInducedMulHom_hom_hom_apply_tprod U.toSubgroup U.isOpen' A _
      m)).trans ?_
  refine Eq.trans ?_ ((congrArg _ (smoothTensorInducedPairHom_hom_apply_tprod.{0, u, u}
    U.isOpen' V.isOpen' φ hψ he s
    (ofSmoothDiscretePair (X := SmoothDiscreteTopRep.of ℤ U.toSubgroup A)
      (Y := SmoothDiscreteTopRep.of ℤ V.toSubgroup B)
      (ofDiscreteModulePair (ψ : V.toSubgroup →* U.toSubgroup)
        f.toAddMonoidHom.toIntLinearMap (map_smul_restrict φ ψ hψ A B hf))) m)).trans
      (smoothTensorInducedMulHom_hom_hom_apply_tprod V.toSubgroup V.isOpen' B s _)).symm
  -- Both sides are twisted products; reindex the left one along `e`.
  rw [map_prod]
  refine (Fintype.prod_equiv e _ _ fun j ↦ ?_).symm
  rw [Subgroup.leftTransversalRep_map_apply]
  refine Eq.trans (congrArg (fun b : B ↦ Subgroup.leftTransversalRep V.toSubgroup s j • b)
    ((ofSmoothDiscretePair_apply (X := SmoothDiscreteTopRep.of ℤ U.toSubgroup A)
      (Y := SmoothDiscreteTopRep.of ℤ V.toSubgroup B)
      (ofDiscreteModulePair (ψ : V.toSubgroup →* U.toSubgroup)
        f.toAddMonoidHom.toIntLinearMap (map_smul_restrict φ ψ hψ A B hf)) (m (e j))).trans
      (ofDiscreteModulePair_hom_apply (ψ : V.toSubgroup →* U.toSubgroup)
        f.toAddMonoidHom.toIntLinearMap (map_smul_restrict φ ψ hψ A B hf) (m (e j))))) ?_
  exact (hf _ _).symm

include hψ he hf in
/-- *Naturality of the Evens norm in characteristic two.* Let $`\varphi : H \to G` be a continuous
homomorphism restricting to $`\psi : V \to U` on compact open subgroups of finite index and inducing
a bijection $`e : H / V \simeq G / U`, and let $`f : A \to B` be a ring homomorphism from a discrete
commutative {lean}`G`-ring to a discrete commutative {lean}`H`-ring, both of characteristic two,
with $`f(\varphi(h) \cdot a) = h \cdot f(a)`. Then pulling back the norm $`N_U^G x` along
$`(\varphi, f)` gives the norm of the pullback of {lean}`x` along $`(\psi, f)`:
$`(\varphi, f)^* (N_U^G x) = N_V^H ((\psi, f)^* x)`, after transporting the degree $`[H : V] n` to
$`[G : U] n`. For {lean}`φ` a quotient map this is compatibility with inflation, and for {lean}`φ`
the identity it is naturality in the coefficient ring. -/
theorem map_evensNormCharTwo {n : ℕ}
    (x : continuousCohomology n (ofDiscreteModule ℤ U.toSubgroup A)) :
    _root_.ContinuousCohomology.resMap φ
        (ofDiscreteModulePair (φ : H →* G) f.toAddMonoidHom.toIntLinearMap hf)
        (Fintype.card (G ⧸ U.toSubgroup) * n) (U.evensNormCharTwo A hA x) =
      (ContinuousCohomology.degreeCast (ofDiscreteModule ℤ H B)
        (by rw [Fintype.card_congr e])).hom
        (V.evensNormCharTwo B hB (_root_.ContinuousCohomology.resMap ψ
          (ofDiscreteModulePair (ψ : V.toSubgroup →* U.toSubgroup)
            f.toAddMonoidHom.toIntLinearMap
            -- The public statement cannot name the private `map_smul_restrict`.
            fun v a ↦ (congrArg f (congrArg (· • a) (hψ v))).trans (hf v a)) n x)) := by
  classical
  obtain ⟨z, hz, rfl⟩ := TopRep.exists_cochainClass_eq x
  let s : V.toSubgroup.LeftTransversal := default
  rw [evensNormCharTwo_cochainClass U A hA (s.map (φ : H →* G) e he),
    TauCeti.ContinuousCohomology.map_cochainClass, evensNormCharTwo_cochainClass V B hB s]
  -- The carrier of `ofDiscreteModule ℤ K A` is `A` by definition, so `hA` and `hB` are the
  -- characteristic-two hypotheses on the coefficients of the tensor inductions.
  exact map_coeffMap_smoothTensorInducedDiagonalClass φ ψ hψ he s
    (X := SmoothDiscreteTopRep.of ℤ U.toSubgroup A)
    (Y := SmoothDiscreteTopRep.of ℤ V.toSubgroup B) _
    (show ∀ a : (ofDiscreteModule ℤ U.toSubgroup A).V, a + a = 0 from hA)
    (show ∀ b : (ofDiscreteModule ℤ V.toSubgroup B).V, b + b = 0 from hB) _ _ _
    (coeffComparison_smoothTensorInducedMulHom φ ψ hψ he s A B hf) z hz

end CharTwo

end Pullback

variable [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]

/-- *The Evens norm commutes with inflation.* For a normal subgroup {lean}`N` contained in
{lean}`U`, inflating to {lean}`G` the norm from the image $`U / N` of {lean}`U` in $`G / N` gives
the norm from {lean}`U` of the inflated class:
$`\operatorname{infl}(N_{U/N}^{G/N} x) = N_U^G (\operatorname{infl}(x))`, after transporting the
degree along $`[G / N : U / N] = [G : U]`. -/
theorem trivialF2Map_quotientMkContinuousMonoidHom_evensNorm {N : Subgroup G} [N.Normal]
    (hNU : N ≤ U.toSubgroup)
    [Fintype ((G ⧸ N) ⧸ (Subgroup.quotientOpenSubgroup N U).toSubgroup)] {n : ℕ}
    (x : continuousCohomology n (trivialF2 (Subgroup.quotientOpenSubgroup N U).toSubgroup)) :
    trivialF2Map (Subgroup.quotientMkContinuousMonoidHom N)
        (Fintype.card ((G ⧸ N) ⧸ (Subgroup.quotientOpenSubgroup N U).toSubgroup) * n)
        ((Subgroup.quotientOpenSubgroup N U).evensNorm x) =
      (ContinuousCohomology.degreeCast (trivialF2 G)
        (by rw [Fintype.card_congr ((QuotientGroup.quotientEquivQuotientMapOfLE hNU).trans
          (Subgroup.quotientEquivOfEq
            (Subgroup.toSubgroup_quotientOpenSubgroup N U).symm))])).hom
        (U.evensNorm (trivialF2Map ⟨Subgroup.quotientOpenSubgroupMap N U,
          Subgroup.continuous_quotientOpenSubgroupMap N U⟩ n x)) :=
  trivialF2Map_evensNorm (U := Subgroup.quotientOpenSubgroup N U) (V := U)
    (Subgroup.quotientMkContinuousMonoidHom N)
    ⟨Subgroup.quotientOpenSubgroupMap N U, Subgroup.continuous_quotientOpenSubgroupMap N U⟩
    (fun u ↦ (Subgroup.coe_quotientOpenSubgroupMap N U u).trans
      (Subgroup.quotientMkContinuousMonoidHom_apply N u).symm)
    (e := (QuotientGroup.quotientEquivQuotientMapOfLE hNU).trans
      (Subgroup.quotientEquivOfEq (Subgroup.toSubgroup_quotientOpenSubgroup N U).symm))
    (fun g ↦ by
      rw [Equiv.trans_apply, QuotientGroup.quotientEquivQuotientMapOfLE_mk,
        Subgroup.quotientEquivOfEq_mk, Subgroup.quotientMkContinuousMonoidHom_apply]) x

end OpenSubgroup
