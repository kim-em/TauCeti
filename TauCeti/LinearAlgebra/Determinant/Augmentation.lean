/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Comp.Basic
public import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of a map augmented by finitely many linear conditions

Let $`f : M \to N` be a linear map with finite-dimensional kernel and cokernel, and let
$`g : M \to V` be a linear map to a finite-dimensional space. The *augmented map*
{name}`LinearMap.prod` of $`f` and $`g`, $`M \to N \times V`, $`m \mapsto (f m, g m)`, imposes the
finitely many conditions $`g` in addition to $`f`. Since $`f` is the composite of
$`\operatorname{prod}(f, g)` with the projection $`N \times V \to N`, the composition law of
determinant lines ({name}`LinearMap.detLineCompEquiv`) relates the determinant lines
$`\det f = \det(\ker f) \otimes (\det(\operatorname{coker} f))^*` of the two maps. The projection is
onto with kernel $`0 \times V`, so its determinant line is $`\det V`
({forward}`LinearMap.detLineFstEquiv`), and this gives the canonical isomorphism

$`\det f \simeq \det(\operatorname{prod}(f, g)) \otimes \det V`

({forward}`LinearMap.detLineEquivProd`). Since $`\det V` is a line, orientations of any two of
$`\det f`, $`\det(\operatorname{prod}(f, g))` and $`V` orient the third.

The typical instance is a Fredholm operator $`f`, the linearization of a moduli problem, augmented
by the evaluation $`g` of its sections at finitely many points, with $`V` the sum of the fibres at
these points. The kernel of $`\operatorname{prod}(f, g)` is then the tangent space of the moduli
space cut down by the point constraints. When {name}`LinearMap.prod` of $`f` and $`g` is bijective,
$`g` maps the kernel of $`f` isomorphically onto $`V` and $`f` is onto, and the isomorphism becomes
$`\det f \simeq \det V` ({forward}`LinearMap.detLineEquivOfBijectiveProd`): it sends
$`u_1 \land \cdots \land u_n \otimes \varphi` to $`g u_1 \land \cdots \land g u_n`, up to the value
of $`\varphi` on the generator of the zero cokernel
({forward}`LinearMap.coe_detLineEquivOfBijectiveProd_tmul`). Comparing an orientation of $`\det f`
with an orientation of $`V` through it is the sign with which a point of the cut-down moduli space
is counted.

## Main declarations

* {forward}`LinearMap.detLineFstEquiv`: the determinant line of the projection $`N \times V \to N`
  is $`\det V`.
* {forward}`LinearMap.detLineEquivProd`: the isomorphism
  $`\det f \simeq \det(\operatorname{prod}(f, g)) \otimes \det V`.
* {forward}`LinearMap.detLineEquivOfBijectiveProd`: for bijective {name}`LinearMap.prod` of $`f` and
  $`g`, the isomorphism $`\det f \simeq \det V`, with its value
  {forward}`LinearMap.coe_detLineEquivOfBijectiveProd_tmul`, its value on the composition law
  ({forward}`LinearMap.detLineEquivOfBijectiveProd_detLineCompEquiv_symm_tmul`), its factorization
  through the kernel of $`f`
  ({forward}`LinearMap.detLineEquivOfBijectiveProd_eq_detLineEquivOfSurjective_trans`) and its
  naturality in $`g` ({forward}`LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr`).
* {forward}`LinearMap.detLineEquivOfBijectiveProd_detLineCongrKerCoker`: isomorphisms of the kernels
  and the cokernels of $`f` and $`f'` compatible with the conditions commute with the isomorphisms
  $`\det f \simeq \det V` and $`\det f' \simeq \det V` (bijectivity of the augmented maps transfers
  by {name}`LinearMap.bijective_prod_iff_of_kerCokerEquiv`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential
  Geom. *44* (1996), 818–893 (orientations of curves through fixed points).
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

variable {K : Type*} [Field K] {M N V : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [AddCommGroup V] [Module K V]

/-! ### The projection $`N \times V \to N` -/

section Fst

variable (K N V)

private theorem finrank_quotient_range_fst : finrank K (N ⧸ range (fst K N V)) = 0 :=
  finrank_quotient_range_eq_zero_of_surjective Prod.fst_surjective

-- `ker (fst K N V)` is `Submodule.snd K N V` by definition.
instance [FiniteDimensional K V] : FiniteDimensional K (ker (fst K N V)) :=
  (Submodule.sndEquiv K N V).symm.finiteDimensional

instance : FiniteDimensional K (N ⧸ range (fst K N V)) :=
  have : Subsingleton (N ⧸ range (fst K N V)) :=
    Submodule.Quotient.subsingleton_iff.mpr (range_eq_top.mpr Prod.fst_surjective)
  inferInstance

/-- *The determinant line of the projection $`N \times V \to N` is $`\det V`.* The projection is
onto, so its cokernel is zero, and its kernel $`0 \times V`, which is {lean}`Submodule.snd K N V`,
is identified with {lean}`V` by the second projection ({name}`Submodule.sndEquiv`). The isomorphism
sends $`w \otimes \varphi` to the image of $`w` in $`\det V`, multiplied by the value of $`\varphi`
on the empty exterior product of the cokernel ({forward}`LinearMap.coe_detLineFstEquiv_tmul`). -/
def detLineFstEquiv : (fst K N V).detLine ≃ₗ[K] TauCeti.detLine K V :=
  TensorProduct.congr (LinearEquiv.detLineCongr (LinearEquiv.ofEq (ker (fst K N V))
      (Submodule.snd K N V) (Submodule.ext fun _ ↦ Iff.rfl) ≪≫ₗ Submodule.sndEquiv K N V))
      ((TauCeti.detLineEquivOfFinrankEqZero (finrank_quotient_range_fst K N V)).symm.dualMap ≪≫ₗ
        ringLmapEquivSelf K K K) ≪≫ₗ
    TensorProduct.rid K _

variable {K N V} in
/-- *The value of {name}`LinearMap.detLineFstEquiv`.* The exterior product of a family {lean}`w` in
the kernel $`0 \times V` of the projection, tensored with {lean}`φ`, goes to the exterior product of
the second components of {lean}`w`, multiplied by the value of {lean}`φ` on the empty exterior
product {lean}`e` of the zero cokernel. -/
theorem coe_detLineFstEquiv_tmul (w : Fin (finrank K (ker (fst K N V))) → ker (fst K N V))
    (φ : Dual K (TauCeti.detLine K (N ⧸ range (fst K N V))))
    (e : Fin (finrank K (N ⧸ range (fst K N V))) → N ⧸ range (fst K N V)) :
    (detLineFstEquiv K N V (exteriorPower.ιMulti K _ w ⊗ₜ φ) : ExteriorAlgebra K V) =
      φ (exteriorPower.ιMulti K _ e) • ExteriorAlgebra.ιMulti K _ fun i ↦ (w i : N × V).2 := by
  have he : e = Fin.elim0 ∘ Fin.cast (finrank_quotient_range_fst K N V) :=
    funext fun i ↦ (Fin.cast (finrank_quotient_range_fst K N V) i).elim0
  rw [detLineFstEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.rid_tmul,
    LinearEquiv.detLineCongr_ιMulti, SetLike.val_smul, exteriorPower.ιMulti_apply_coe,
    ← Function.comp_assoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast, he]
  simp [ringLmapEquivSelf_apply, Function.comp_def, -LinearMap.ker_fst]

end Fst

/-! ### The augmented map {name}`LinearMap.prod` of $`f` and $`g` -/

section Prod

variable (f : M →ₗ[K] N) (g : M →ₗ[K] V)

instance [FiniteDimensional K (ker f)] : FiniteDimensional K (ker (f.prod g)) :=
  Module.Finite.of_injective _ (Submodule.inclusion_injective ((ker_prod f g).trans_le inf_le_left))

instance [FiniteDimensional K V] [FiniteDimensional K (N ⧸ range f)] :
    FiniteDimensional K ((N × V) ⧸ range (f.prod g)) :=
  -- `coker (f.prod g)` sits between `ker (fst)`, a copy of `V`, and `coker (fst ∘ₗ f.prod g)`,
  -- which is `coker f` since `fst ∘ₗ f.prod g = f`.
  have : FiniteDimensional K (N ⧸ range (fst K N V ∘ₗ f.prod g)) := by
    rw [LinearMap.fst_comp_prod]
    infer_instance
  ((f.prod g).exact_kerToCoker_cokerToCokerComp (fst K N V)).moduleFinite

variable [FiniteDimensional K V] [FiniteDimensional K (ker f)] [FiniteDimensional K (N ⧸ range f)]

/-- *The determinant line of an augmented map.* For $`f : M \to N` with finite-dimensional kernel
and cokernel and $`g : M \to V` with {lean}`V` finite-dimensional, the canonical isomorphism

$`\det f \simeq \det(\operatorname{prod}(f, g)) \otimes \det V`.

It is the composition law {name}`LinearMap.detLineCompEquiv` for {lean}`f = fst K N V ∘ₗ f.prod g`,
followed by the identification {name}`LinearMap.detLineFstEquiv` of the determinant line of the
projection {lean}`fst : N × V → N` with $`\det V` ({forward}`LinearMap.detLineEquivProd_def`). -/
def detLineEquivProd : f.detLine ≃ₗ[K] (f.prod g).detLine ⊗[K] TauCeti.detLine K V :=
  -- `fst ∘ₗ f.prod g` is `f` by definition: `LinearMap.fst_comp_prod` is proved by `rfl`.
  (f.prod g).detLineCompEquiv (fst K N V) ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl K _) (detLineFstEquiv K N V)

theorem detLineEquivProd_def :
    f.detLineEquivProd g = (f.prod g).detLineCompEquiv (fst K N V) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl K _) (detLineFstEquiv K N V) :=
  (rfl)

end Prod

/-! ### Bijective augmented maps -/

section Bijective

variable (f : M →ₗ[K] N) (g : M →ₗ[K] V)

/-- *The determinant line of a bijective augmented map.* When {lean}`f.prod g` is bijective, its
determinant line is {lean}`K` ({name}`LinearMap.detLineEquivOfBijective`), and
{name}`LinearMap.detLineEquivProd` becomes an isomorphism $`\det f \simeq \det V`. In this case
{lean}`g` maps the kernel of {lean}`f` isomorphically onto {lean}`V` and {lean}`f` is onto, so the
kernel and cokernel of {lean}`f` are finite-dimensional, and the isomorphism sends
$`u_1 \land \cdots \land u_n \otimes \varphi` to $`g u_1 \land \cdots \land g u_n` up to the value
of $`\varphi` on the generator of the zero cokernel
({forward}`LinearMap.coe_detLineEquivOfBijectiveProd_tmul`). -/
def detLineEquivOfBijectiveProd [FiniteDimensional K V] (h : Function.Bijective (f.prod g)) :
    f.detLine ≃ₗ[K] TauCeti.detLine K V :=
  have := finite_ker_of_injective_prod h.1
  have := subsingleton_quotient_range_of_surjective_prod h.2
  f.detLineEquivProd g ≪≫ₗ
    TensorProduct.congr (detLineEquivOfBijective h) (LinearEquiv.refl K _) ≪≫ₗ
    TensorProduct.lid K _

/-- The computation behind {forward}`LinearMap.coe_detLineEquivOfBijectiveProd_tmul`, for a
bijective map $`F : M \to N \times V` and the composite {lean}`fst K N V ∘ₗ F`, which for
$`F = \operatorname{prod}(f, g)` is $`f`. -/
private theorem coe_lid_detLineCompEquiv_fst_tmul (F : M →ₗ[K] N × V) [FiniteDimensional K V]
    [FiniteDimensional K (ker F)] [FiniteDimensional K ((N × V) ⧸ range F)]
    (h : Function.Bijective F) (u : Fin (finrank K (ker (fst K N V ∘ₗ F))) → ker (fst K N V ∘ₗ F))
    (φ : Dual K (TauCeti.detLine K (N ⧸ range (fst K N V ∘ₗ F))))
    (e : Fin (finrank K (N ⧸ range (fst K N V ∘ₗ F))) → N ⧸ range (fst K N V ∘ₗ F)) :
    (TensorProduct.lid K (TauCeti.detLine K V) (TensorProduct.congr (detLineEquivOfBijective h)
        (LinearEquiv.refl K _) (TensorProduct.congr (LinearEquiv.refl K _) (detLineFstEquiv K N V)
          (F.detLineCompEquiv (fst K N V) (exteriorPower.ιMulti K _ u ⊗ₜ φ)))) :
        ExteriorAlgebra K V) =
      φ (exteriorPower.ιMulti K _ e) • ExteriorAlgebra.ιMulti K _ fun i ↦ (F (u i)).2 := by
  -- `F` is bijective, so `ker (fst ∘ₗ F) → ker fst` is injective and the other families of
  -- `LinearMap.detLineCompEquiv_tmul` are empty.
  have h₀ := finrank_quotient_range_fst K N V
  have hker : finrank K (ker F) = 0 := finrank_ker_eq_zero_of_injective h.1
  have hcoker : finrank K ((N × V) ⧸ range F) = 0 :=
    finrank_quotient_range_eq_zero_of_surjective h.2
  have hcf : finrank K (N ⧸ range (fst K N V ∘ₗ F)) = 0 :=
    finrank_quotient_range_eq_zero_of_surjective (Prod.fst_surjective.comp h.2)
  have hv : finrank K (range (F.kerCompToKer (fst K N V))) = finrank K (ker (fst K N V ∘ₗ F)) :=
    finrank_range_of_inj fun x y hxy ↦ Subtype.ext (h.1 (by
      rw [← coe_kerCompToKer_apply F (fst K N V) x, ← coe_kerCompToKer_apply F (fst K N V) y]
      exact congrArg Subtype.val hxy))
  have hw : finrank K (range (F.kerToCoker (fst K N V))) = 0 :=
    Nat.le_zero.mp ((Submodule.finrank_le _).trans_eq hcoker)
  have hx : finrank K (range (F.cokerToCokerComp (fst K N V))) = 0 :=
    Nat.le_zero.mp ((finrank_range_le _).trans_eq hcoker)
  have hK : finrank K (ker (fst K N V)) = finrank K (range (F.kerCompToKer (fst K N V))) +
      finrank K (range (F.kerToCoker (fst K N V))) :=
    finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      (F.exact_kerCompToKer_kerToCoker (fst K N V))
  have hK' : finrank K (ker (fst K N V)) = finrank K (ker (fst K N V ∘ₗ F)) := by
    rw [hK, hw, add_zero, hv]
  let w : Fin _ → ker (fst K N V) := Fin.elim0 ∘ Fin.cast hw
  let a := F.kerCompToKer (fst K N V) ∘ u ∘ Fin.cast hK'
  rw [F.detLineCompEquiv_tmul (fst K N V) (Fin.elim0 ∘ Fin.cast hker) (u ∘ Fin.cast hv) w
      (Fin.elim0 ∘ Fin.cast hx) (Fin.elim0 ∘ Fin.cast h₀)
      (β := exteriorPower.ιMulti K _ u) ?_ (γ := exteriorPower.ιMulti K _ a) ?_
      (δ := exteriorPower.ιMulti K _ (Fin.elim0 ∘ Fin.cast hcoker)) ?_
      (ε := exteriorPower.ιMulti K _ e) ?_ φ
      (ψ := (TauCeti.detLineEquivOfFinrankEqZero hcoker :
        TauCeti.detLine K ((N × V) ⧸ range F) →ₗ[K] K)) (by simp)
      (χ := (TauCeti.detLineEquivOfFinrankEqZero h₀ :
        TauCeti.detLine K (N ⧸ range (fst K N V)) →ₗ[K] K)) (by simp)]
  · simp only [map_smul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul,
      SetLike.val_smul, detLineEquivOfBijective_tmul_ιMulti h _ _ (Fin.elim0 ∘ Fin.cast hcoker),
      LinearEquiv.coe_toLinearMap, TauCeti.detLineEquivOfFinrankEqZero_ιMulti, one_smul,
      coe_detLineFstEquiv_tmul _ _ (Fin.elim0 ∘ Fin.cast h₀)]
    -- The second components of `a` are those of `F ∘ u`.
    have ha : (fun i ↦ (a i : N × V).2) = (fun i ↦ (F (u i)).2) ∘ Fin.cast hK' :=
      funext fun i ↦ congrArg Prod.snd (coe_kerCompToKer_apply F (fst K N V) _)
    rw [ha, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  · rw [exteriorPower.ιMulti_apply_coe,
      TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_left hker,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  · rw [exteriorPower.ιMulti_apply_coe,
      TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right hw]
    simp only [a, ← Function.comp_assoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  · rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero hcoker,
      TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_left hw,
      TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero hx]
  · rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero hcf,
      TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_left hx,
      TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero h₀]

variable [FiniteDimensional K V]

/-- *The value of {name}`LinearMap.detLineEquivOfBijectiveProd`.* For a family {lean}`u` of
$`\dim(\ker f)` vectors of the kernel of {lean}`f`, the exterior product of {lean}`u` tensored with
{lean}`φ` goes to the exterior product of $`g \circ u` in {lean}`V`, multiplied by the value of
{lean}`φ` on the empty exterior product {lean}`e` of the zero cokernel of {lean}`f`. In particular,
an orientation of $`\det f` and an orientation of {lean}`V` agree exactly when, for a basis
{lean}`u` of {lean}`ker f` positive for the first, $`g \circ u` is positive for the second. -/
theorem coe_detLineEquivOfBijectiveProd_tmul (h : Function.Bijective (f.prod g))
    (u : Fin (finrank K (ker f)) → ker f) (φ : Dual K (TauCeti.detLine K (N ⧸ range f)))
    (e : Fin (finrank K (N ⧸ range f)) → N ⧸ range f) :
    (f.detLineEquivOfBijectiveProd g h (exteriorPower.ιMulti K _ u ⊗ₜ φ) :
        ExteriorAlgebra K V) =
      φ (exteriorPower.ιMulti K _ e) • ExteriorAlgebra.ιMulti K _ (g.domRestrict (ker f) ∘ u) :=
  have := finite_ker_of_injective_prod h.1
  have := subsingleton_quotient_range_of_surjective_prod h.2
  -- `fst ∘ₗ f.prod g` is `f` by definition (`LinearMap.fst_comp_prod` is proved by `rfl`), and
  -- `((f.prod g) x).2` is `g x`.
  coe_lid_detLineCompEquiv_fst_tmul (f.prod g) h u φ e

/-- *{name}`LinearMap.detLineEquivOfBijectiveProd` on the composition law.* Through the composition
law for {lean}`f = fst K N V ∘ₗ f.prod g`, an element $`z \otimes w` of
$`\det(\operatorname{prod}(f, g)) \otimes \det(\operatorname{fst})` goes to the value of {lean}`z`
under the trivialization of the determinant line of the bijective map {lean}`f.prod g`
({name}`LinearMap.detLineEquivOfBijective`) times the image of {lean}`w` in $`\det V`
({name}`LinearMap.detLineFstEquiv`). -/
theorem detLineEquivOfBijectiveProd_detLineCompEquiv_symm_tmul (h : Function.Bijective (f.prod g))
    [FiniteDimensional K (ker f)] [FiniteDimensional K (N ⧸ range f)] (z : (f.prod g).detLine)
    (w : (fst K N V).detLine) :
    f.detLineEquivOfBijectiveProd g h (((f.prod g).detLineCompEquiv (fst K N V)).symm (z ⊗ₜ w)) =
      detLineEquivOfBijective h z • detLineFstEquiv K N V w := by
  -- `detLineEquivOfBijectiveProd` is `detLineCompEquiv` followed by the two identifications. Its
  -- definition builds the finiteness instances of `f.prod g` with `have`, so the composite of
  -- `LinearEquiv.trans` does not match `LinearEquiv.trans_apply` syntactically; restate it with the
  -- instances in scope.
  change TensorProduct.lid K _ (TensorProduct.congr (detLineEquivOfBijective h)
    (LinearEquiv.refl K _) (TensorProduct.congr (LinearEquiv.refl K _) (detLineFstEquiv K N V)
      ((f.prod g).detLineCompEquiv (fst K N V)
        (((f.prod g).detLineCompEquiv (fst K N V)).symm (z ⊗ₜ w))))) = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul]

/-- *{name}`LinearMap.detLineEquivOfBijectiveProd` through the kernel.* For bijective
{lean}`f.prod g`, the map {lean}`f` is onto, so its determinant line is that of its kernel
({name}`LinearMap.detLineEquivOfSurjective`), and {lean}`g` maps the kernel of {lean}`f`
isomorphically onto {lean}`V`. The isomorphism $`\det f \simeq \det V` is the composite of these two
identifications. -/
theorem detLineEquivOfBijectiveProd_eq_detLineEquivOfSurjective_trans
    (h : Function.Bijective (f.prod g)) :
    f.detLineEquivOfBijectiveProd g h =
      f.detLineEquivOfSurjective (Prod.fst_surjective.comp h.2) ≪≫ₗ
        (LinearEquiv.ofBijective (g.domRestrict (ker f))
          (bijective_domRestrict_of_bijective_prod h)).detLineCongr := by
  have := finite_ker_of_injective_prod h.1
  -- Both sides are linear, so it suffices to compare them on `u₁ ∧ ⋯ ∧ uₙ ⊗ φ`.
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext ?_)
  refine LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ (ker f))
    fun u ↦ LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, coe_detLineEquivOfBijectiveProd_tmul f g h u φ 0]
  rw [detLineEquivOfSurjective_tmul_ιMulti (Prod.fst_surjective.comp h.2) _ φ 0, map_smul,
    SetLike.val_smul, LinearEquiv.coe_detLineCongr, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti]
  -- The two families agree by definition: `LinearEquiv.ofBijective_apply` is proved by `rfl`.
  congr 2

/-- *Naturality of {name}`LinearMap.detLineEquivOfBijectiveProd` in the conditions.* If the
conditions {lean}`g'` are the conditions {lean}`g` followed by an isomorphism $`\psi : V \simeq V'`,
the isomorphism $`\det f \simeq \det V'` of {lean}`g'` is that of {lean}`g` followed by the
isomorphism $`\det V \simeq \det V'` induced by {lean}`ψ`. For instance, listing finitely many point
conditions in another order permutes the factors of {lean}`V`, and transports the isomorphism along
the permutation. -/
theorem detLineEquivOfBijectiveProd_eq_trans_detLineCongr {V' : Type*} [AddCommGroup V']
    [Module K V'] [FiniteDimensional K V'] {g' : M →ₗ[K] V'} (ψ : V ≃ₗ[K] V')
    (hg : ∀ m, g' m = ψ (g m)) (h : Function.Bijective (f.prod g))
    (h' : Function.Bijective (f.prod g')) :
    f.detLineEquivOfBijectiveProd g' h' =
      f.detLineEquivOfBijectiveProd g h ≪≫ₗ ψ.detLineCongr := by
  have := finite_ker_of_injective_prod h.1
  -- Both sides are linear, so it suffices to compare them on `u₁ ∧ ⋯ ∧ uₙ ⊗ φ`.
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext ?_)
  refine LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ (ker f))
    fun u ↦ LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply,
    coe_detLineEquivOfBijectiveProd_tmul f g' h' u φ 0, LinearEquiv.coe_detLineCongr,
    coe_detLineEquivOfBijectiveProd_tmul f g h u φ 0, map_smul, ExteriorAlgebra.map_apply_ιMulti]
  congr 2
  funext i
  simp [hg]

end Bijective

/-! ### Transport along isomorphisms of kernels and cokernels -/

section KerCoker

variable {M' N' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  {f : M →ₗ[K] N} {g : M →ₗ[K] V} {f' : M' →ₗ[K] N'} {g' : M' →ₗ[K] V}

variable [FiniteDimensional K V]

/-- *Naturality of {name}`LinearMap.detLineEquivOfBijectiveProd` along kernels and cokernels.* Let
{lean}`e₁` and {lean}`e₂` be isomorphisms of the kernels and of the cokernels of {lean}`f` and
{lean}`f'`, with {lean}`e₁` compatible with the conditions: {lean}`∀ k, g' (e₁ k) = g k` on the
kernel of {lean}`f`. When the augmented maps are bijective, the isomorphism $`\det f' \simeq \det V`
of {lean}`g'`, after the isomorphism $`\det f \simeq \det f'` induced by {lean}`e₁` and {lean}`e₂`
({name}`LinearMap.detLineCongrKerCoker`), is the isomorphism $`\det f \simeq \det V` of {lean}`g`.
So an orientation of $`\det f` and its transport to $`\det f'` are compared with the same
orientation of {lean}`V`. The typical instance is an elliptic operator realized on two Sobolev
scales, augmented by the evaluation at finitely many points. -/
theorem detLineEquivOfBijectiveProd_detLineCongrKerCoker (e₁ : ker f ≃ₗ[K] ker f')
    (e₂ : (N ⧸ range f) ≃ₗ[K] N' ⧸ range f') (hg : ∀ k, g' (e₁ k) = g k)
    (h : Function.Bijective (f.prod g)) (h' : Function.Bijective (f'.prod g')) (x : f.detLine) :
    f'.detLineEquivOfBijectiveProd g' h' (detLineCongrKerCoker e₁ e₂ x) =
      f.detLineEquivOfBijectiveProd g h x := by
  have := finite_ker_of_injective_prod h.1
  have := finite_ker_of_injective_prod h'.1
  suffices H : (f'.detLineEquivOfBijectiveProd g' h').toLinearMap ∘ₗ
      (detLineCongrKerCoker e₁ e₂).toLinearMap =
        (f.detLineEquivOfBijectiveProd g h).toLinearMap from LinearMap.congr_fun H x
  -- Both sides are linear, so it suffices to compare them on `u₁ ∧ ⋯ ∧ uₙ ⊗ φ`.
  refine TensorProduct.ext ?_
  refine LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ (ker f))
    fun u ↦ LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [compr₂ₛₗ_apply, TensorProduct.mk_apply, coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, detLineCongrKerCoker_tmul, LinearEquiv.detLineCongr_ιMulti,
    coe_detLineEquivOfBijectiveProd_tmul f' g' h' _ _ 0,
    coe_detLineEquivOfBijectiveProd_tmul f g h u φ 0, LinearMap.coe_comp,
    LinearEquiv.detLineCongr_symm, LinearEquiv.detLineCongr_ιMulti]
  -- The empty family of the cokernel of `f'` is carried to the empty family of that of `f`, and
  -- `g' ∘ e₁ = g` on the kernel of `f`.
  have h₀ : (⇑e₂.symm ∘ (0 : Fin (finrank K (N' ⧸ range f')) → N' ⧸ range f') ∘
      Fin.cast e₂.symm.finrank_eq.symm) = 0 := funext fun _ ↦ by simp
  have h₁ : (g'.domRestrict (ker f') ∘ (⇑e₁ ∘ u ∘ Fin.cast e₁.finrank_eq.symm)) =
      (g.domRestrict (ker f) ∘ u) ∘ Fin.cast e₁.finrank_eq.symm := funext fun _ ↦ by simp [hg]
  rw [h₀, h₁, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]

end KerCoker

end LinearMap
