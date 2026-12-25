/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.WeilOperators
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.Cocycle
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteRestriction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic Weil representation

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`(j, \alpha, \upsilon)`, containing a
primitive fourth and a primitive seventh root of unity, and let $`s` be signs on a finite set
$`\iota`. The adelic unitary group $`G(s) = G_{\infty}(s) \times G_f` acts on $`\mathbb{A}^{\iota}`
with the adelic multiplier $`\Delta`, whose cocycle on the adelic vacuum is the finite cocycle
$`c_f` ({name}`TauCeti.WeilData.adelicMultiplier_cocycle_eq`), and $`c_f = 1`
({name}`TauCeti.WeilData.unitaryFinMultiplier_cocycle_eq_one`). So the Weil operators of $`\Delta`
on the space of data $`\mathcal{S}(V)` form a representation $`\omega_V` of $`G(s)`
({forward}`TauCeti.WeilData.dataWeilRep`).

It is jointly continuous, preserves $`\langle \cdot, \cdot \rangle`, intertwines $`\varrho(x)` with
$`\varrho(g x)`, has vacuum coefficient
$`\langle \mathrm{vac}, \omega_V(g) \mathrm{vac} \rangle = (\operatorname{conj} \Delta(g))^{-1}`,
and satisfies
$`\|\omega_V(g)\| \le \|\mathrm{vac}\| \cdot |\Delta(g)| \le \|\mathrm{vac}\| \cdot \prod_w \|\Phi_w g_w\|^{|\iota|} \cdot [\hat{O}^{\iota} : \hat{O}^{\iota} \cap g_f^{-1}\hat{O}^{\iota}]^{1/2}`.
Bounded maps out of $`\mathcal{S}(V)` are determined by their values on the vectors
$`\omega_V(g) \varrho(y) \mathrm{vac}` for one $`g`. Along the orthogonal sum of the Fock datum of
the real coordinates and the finite datum, $`\omega_V(g)` is the tensor product of the Fock Weil
operator of $`(\Phi_w g_w)_w` and of $`\omega_V(g_f)`:
$`\omega_V(g)(v \otimes f) = \omega(g_{\infty}) v \otimes \omega_V(g_f) f`, and on external products
of Fock vectors $`\omega(g_{\infty})` acts place by place.

## Main definitions

* {forward}`TauCeti.WeilData.dataWeilRep`: the adelic Weil representation $`\omega_V` of $`G(s)` on
  $`\mathcal{S}(V)`.

## Main results

* {forward}`TauCeti.WeilData.adelicMultiplier_cocycle_eq_one`: the cocycle of $`\Delta` on the
  adelic vacuum is trivial.
* {forward}`TauCeti.WeilData.continuous_dataWeilRep`,
  {forward}`TauCeti.WeilData.innerSL_dataWeilRep`,
  {forward}`TauCeti.WeilData.dataWeilRep_dataHeisenbergRep`,
  {forward}`TauCeti.WeilData.innerSL_dataVacuum_dataWeilRep_dataVacuum`,
  {forward}`TauCeti.WeilData.norm_dataWeilRep_le`,
  {forward}`TauCeti.WeilData.norm_dataWeilRep_le_prod`: the laws of $`\omega_V`.
* {forward}`TauCeti.WeilData.dataWeilRep_finHeisenbergOp`:
  $`\omega_V(g) \varrho_f(z) = \varrho_f(g_f z) \omega_V(g)` for the finite Heisenberg operators
  $`\varrho_f`.
* {forward}`TauCeti.WeilData.hom_ext_dataWeilRep`: two bounded maps out of $`\mathcal{S}(V)` that
  agree on all $`\omega_V(g) \varrho(y) \mathrm{vac}` are equal.
* {forward}`TauCeti.WeilData.dataWeilRep_realIntegrated`,
  {forward}`TauCeti.WeilData.dataWeilRep_realIntegrated_piTensor`:
  $`\omega_V(g)(v \otimes f) = \omega(g_{\infty}) v \otimes \omega_V(g_f) f`, and its form on
  external products of Fock vectors over the infinite places;
  {forward}`TauCeti.WeilData.dataWeilRep_ofFinite_realIntegrated`:
  $`\omega_V(g)(v \otimes f) = v \otimes \omega_V(g) f` for $`g \in G_f`.

## References

* S. S. Kudla, _Splitting metaplectic covers of dual reductive pairs_, Israel J. Math. 87 (1994).
* M. Harris, S. S. Kudla and W. J. Sweet, _Theta dichotomy for unitary groups_, J. Amer. Math. Soc.
  9 (1996).

## Attribution

Ported from the source's definition of the adelic action, its Weil operator $`\omega`, its
continuity lemma for $`\omega`, its lemma intertwining $`\omega` with $`\rho`,
[New.Space.dataInner\_omega][AdelicRepresentation-400], its vacuum coefficient lemma for
$`\omega`, its norm bound for $`\omega` and its extensionality lemma on the vacuum translates in
[src/Lib/Weil/Construction/AdelicRepresentation.lean][AdelicRepresentation], and from the source's
integrated form of $`\omega` and [New.Space.omega\_finHeisenbergOp][VacuumProjections-213] in
[src/Lib/Weil/Construction/VacuumProjections.lean][VacuumProjections], of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the roots of unity come from a primitive $`5040`-th root
of unity assumed of $`E`; here they are hypotheses. The tensor factorisation is proved here on the
pure tensors of the orthogonal sum, through
{name}`TauCeti.HeisenbergDatum.OrthogonalSum.weilRep_tmul`.

[AdelicRepresentation]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/AdelicRepresentation.lean
[VacuumProjections]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/VacuumProjections.lean
[AdelicRepresentation-400]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/AdelicRepresentation.lean#L400
[VacuumProjections-213]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/VacuumProjections.lean#L213
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇

/-- *The cocycle of the adelic multiplier is trivial*: for {lean}`E` containing a primitive fourth
and a primitive seventh root of unity, the cocycle of $`\Delta` on the adelic vacuum is $`1`. -/
theorem adelicMultiplier_cocycle_eq_one (g h : adelicUnitaryGroup E s) :
    (W.adelicMultiplier s).cocycle (W.adelicVacuum ι) g h = 1 := by
  classical
  rw [adelicMultiplier_cocycle_eq, W.unitaryFinMultiplier_cocycle_eq_one h₄ h₇]

variable (s) in
/-- The *adelic Weil representation* $`\omega_V` of $`G(s)` on the space of data $`\mathcal{S}(V)`:
$`\omega_V(g) f = \Delta(g) \cdot \int f(y) \cdot \varrho(g y) \mathrm{vac} \, d\mu(y)`, the Weil
representation of the adelic multiplier $`\Delta`, whose cocycle is trivial. -/
def dataWeilRep : adelicUnitaryGroup E s →* W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  weilRep (W.adelicVacuum ι) (W.adelicMultiplier s) (W.adelicMultiplier_cocycle_eq_one h₄ h₇)

/-- $`\omega_V` is the Weil representation of the adelic multiplier: {name}`dataWeilRep` is defined
to be it. -/
theorem dataWeilRep_eq :
    W.dataWeilRep s h₄ h₇ =
      weilRep (W.adelicVacuum ι) (W.adelicMultiplier s) (W.adelicMultiplier_cocycle_eq_one h₄ h₇) :=
  (rfl)

/-! ### The laws of $`\omega_V` -/

/-- *$`\omega_V` is jointly continuous*: $`(g, f) \mapsto \omega_V(g) f` is continuous on
$`G(s) \times \mathcal{S}(V)`. -/
theorem continuous_dataWeilRep :
    Continuous fun p : adelicUnitaryGroup E s × W.spaceOfData s ↦
      W.dataWeilRep s h₄ h₇ p.1 p.2 := by
  rw [dataWeilRep_eq]
  exact continuous_weilRep ..

/-- *$`\omega_V` preserves the inner product*:
$`\langle\omega_V(g) f, \omega_V(g) f'\rangle = \langle f, f'\rangle`. -/
@[simp]
theorem innerSL_dataWeilRep (g : adelicUnitaryGroup E s) (f f' : W.spaceOfData s) :
    innerSL (W.dataWeilRep s h₄ h₇ g f) (W.dataWeilRep s h₄ h₇ g f') = innerSL f f' := by
  rw [dataWeilRep_eq]
  exact innerSL_weilRep ..

/-- *$`\omega_V` intertwines the Heisenberg operators*:
$`\omega_V(g) \varrho(x) f = \varrho(g x) \omega_V(g) f`. -/
theorem dataWeilRep_dataHeisenbergRep (g : adelicUnitaryGroup E s)
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s x f) =
      W.dataHeisenbergRep s (g • x) (W.dataWeilRep s h₄ h₇ g f) := by
  rw [dataHeisenbergRep_eq, dataWeilRep_eq]
  exact weilRep_heisenbergRep ..

/-- *$`\omega_V` moves the finite Heisenberg operators*:
$`\omega_V(g) \varrho_f(z) f = \varrho_f(g_f z) \omega_V(g) f`. -/
theorem dataWeilRep_finHeisenbergOp (g : adelicUnitaryGroup E s) (z : ι → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.finHeisenbergOp s z f) =
      W.finHeisenbergOp s (adelicUnitaryGroup.finitePart E s g • z)
        (W.dataWeilRep s h₄ h₇ g f) := by
  classical
  have h : g • W.finVec z = W.finVec (adelicUnitaryGroup.finitePart E s g • z) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero]
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smul, dataWeilRep_dataHeisenbergRep, h,
    semichar_unitary_smul]

/-- $`\omega_V(g) \omega_V(g^{-1}) f = f`. -/
@[simp]
theorem dataWeilRep_dataWeilRep_inv (g : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.dataWeilRep s h₄ h₇ g⁻¹ f) = f := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- *The vacuum coefficient of $`\omega_V`*:
$`\langle \mathrm{vac}, \omega_V(g) \mathrm{vac} \rangle = (\operatorname{conj} \Delta(g))^{-1}`. -/
theorem innerSL_dataVacuum_dataWeilRep_dataVacuum (g : adelicUnitaryGroup E s) :
    innerSL (W.dataVacuum s) (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (conj (W.weilMultiplier g))⁻¹ := by
  rw [innerSL_dataVacuum, dataVacuum_eq, ← adelicMultiplier_apply, dataWeilRep_eq]
  exact eq_inv_of_mul_eq_one_right (conj_mul_weilRep_vacuum_apply_zero ..)

/-- *The norm bound for $`\omega_V`*: $`\|\omega_V(g)\| \le \|\mathrm{vac}\| \cdot |\Delta(g)|`. -/
theorem norm_dataWeilRep_le (g : adelicUnitaryGroup E s) :
    ‖W.dataWeilRep s h₄ h₇ g‖ ≤ ‖W.dataVacuum s‖ * ‖W.weilMultiplier g‖ := by
  rw [dataWeilRep_eq, dataVacuum_eq, ← adelicMultiplier_apply]
  exact norm_weilRep_le ..

open scoped Matrix.Norms.L2Operator in
/-- *The explicit norm bound for $`\omega_V`*:
$`\|\omega_V(g)\| \le \|\mathrm{vac}\| \cdot \prod_w \|\Phi_w g_w\|^{|\iota|} \cdot [\hat{O}^{\iota} : \hat{O}^{\iota} \cap g_f^{-1} \hat{O}^{\iota}]^{1/2}`,
with $`\|\Phi_w g_w\|` the operator norm for the standard hermitian norm on $`\mathbb{C}^{\iota}`.
-/
theorem norm_dataWeilRep_le_prod (g : adelicUnitaryGroup E s) :
    ‖W.dataWeilRep s h₄ h₇ g‖ ≤ ‖W.dataVacuum s‖ *
      ((∏ w : InfinitePlace E, ‖((Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g) :
        GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι) *
        √(finiteAdelicUnitaryGroup.relIndexLattice (adelicUnitaryGroup.finitePart E s g))) :=
  (W.norm_dataWeilRep_le h₄ h₇ g).trans
    (mul_le_mul_of_nonneg_left (W.norm_weilMultiplier_le g) (norm_nonneg _))

/-! ### Uniqueness on moved translates of the vacuum -/

/-- *Bounded maps are determined on the moved translates of the vacuum*: two bounded maps out of
$`\mathcal{S}(V)` that agree on $`\omega_V(g) \varrho(y) \mathrm{vac}` for one $`g \in G(s)` and all
$`y \in \mathbb{A}^{\iota}` are equal. -/
theorem hom_ext_dataWeilRep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L L' : W.spaceOfData s →L[ℂ] X} (g : adelicUnitaryGroup E s)
    (h : ∀ y, L (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s))) =
      L' (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s y (W.dataVacuum s)))) :
    L = L' :=
  hom_ext_weilRep _ g _ <| by
    simpa only [dataWeilRep_eq, dataHeisenbergRep_eq, dataVacuum_eq] using h

/-! ### The tensor factorisation -/

section Tensor

variable [DecidableEq (InfinitePlace E)]

/-- *$`\omega_V` on pure tensors*: along the orthogonal sum of the Fock datum of the real
coordinates and the finite datum,
$`\omega_V(g)(a \otimes b) = \omega((\Phi_w g_w)_w) a \otimes \omega_f(g_f) b`, for the Fock Weil
operator of the block diagonal element $`(\Phi_w g_w)_w` and the Weil operator of the finite
multiplier. -/
theorem dataWeilRep_tmul (g : adelicUnitaryGroup E s)
    (a : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
    (b : ReproducingModel (W.finiteDatum ι) (finiteVectorMeasure (𝓞 E) E ι) (W.finiteVacuum ι)) :
    W.dataWeilRep s h₄ h₇ g ((W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι) a b) =
      (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι)
        (Fock.weilRep _ (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) a)
        (weilRep (W.finiteVacuum ι) (W.unitaryFinMultiplier ι)
          (W.unitaryFinMultiplier_cocycle_eq_one h₄ h₇) (adelicUnitaryGroup.finitePart E s g)
          b) := by
  rw [dataWeilRep_eq]
  exact (W.adelicOrthogonalSum s).weilRep_tmul a b (W.adelicMultiplier s) (Fock.multiplier _)
    (W.unitaryFinMultiplier ι) _ _ _
    (by rw [adelicMultiplier_apply]; exact W.weilMultiplier_eq_mul g)
    (fun x ↦ by rw [adelicOrthogonalSum_equiv]; exact W.smul_coordEquiv g x)

/-- *The tensor factorisation of $`\omega_V`*:
$`\omega_V(g)(v \otimes f) = \omega(g_{\infty}) v \otimes \omega_V(g_f) f`, where $`\otimes` is the
real insertion, $`\omega(g_{\infty})` is the Fock Weil operator of the block diagonal element
$`(\Phi_w g_w)_w`, and $`g_f` acts as $`(1, g_f) \in G(s)`. -/
theorem dataWeilRep_realIntegrated (g : adelicUnitaryGroup E s)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f) =
      W.realIntegrated s
        (Fock.weilRep _ (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) v)
        (W.dataWeilRep s h₄ h₇
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) f) := by
  -- The real insertion of `v` into a pure tensor `a ⊗ b` is `a 0 • v ⊗ b`.
  have h_ins (u a : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s))
      (b : ReproducingModel (W.finiteDatum ι) (finiteVectorMeasure (𝓞 E) E ι)
        (W.finiteVacuum ι)) :
      W.realIntegrated s u ((W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι) a b) =
        a 0 • (W.adelicOrthogonalSum s).tmul (W.vacuumMeasure ι) u b := by
    rw [realIntegrated_eq_tmul, finiteRestriction_tmul, map_smul]
  -- Both sides are bounded in `f`; compare them on translates of the vacuum, which are pure
  -- tensors of translates of the two vacua.
  suffices h_comp : W.dataWeilRep s h₄ h₇ g ∘L W.realIntegrated s v =
      W.realIntegrated s
        (Fock.weilRep _ (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) v) ∘L
        W.dataWeilRep s h₄ h₇
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) from
    DFunLike.congr_fun h_comp f
  refine hom_ext ((W.adelicOrthogonalSum s).equiv.surjective.forall.mpr fun ⟨a, b⟩ ↦ ?_)
  rw [(W.adelicOrthogonalSum s).heisenbergRep_equiv_vacuum (μ₁ := Fock.measure _)
    (μ₂ := finiteVectorMeasure (𝓞 E) E ι)]
  simp only [ContinuousLinearMap.comp_apply, h_ins, map_smul, dataWeilRep_tmul,
    adelicUnitaryGroup.infinitePart_ofFinite, adelicUnitaryGroup.finitePart_ofFinite, map_one,
    one_apply_eq_self]

/-- An element of $`G_f` acts on the real insertion through the second factor:
$`\omega_V(g) (v \otimes f) = v \otimes \omega_V(g) f` for $`g \in G_f`, acting as
$`(1, g) \in G(s)`. -/
theorem dataWeilRep_ofFinite_realIntegrated (g : finiteAdelicUnitaryGroup E ι)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.realIntegrated s v f) =
      W.realIntegrated s v (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) := by
  rw [dataWeilRep_realIntegrated, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofFinite, map_one, map_one, one_apply_eq_self]

/-- *The tensor factorisation of $`\omega_V` on external products*: for Fock vectors $`v_w` at the
infinite places,
$`\omega_V(g)((\bigotimes_w v_w) \otimes f) = (\bigotimes_w \omega(\Phi_w g_w) v_w) \otimes \omega_V(g_f) f`,
where $`\bigotimes_w` is the external product of the Fock spaces of the signs {lean}`s`. -/
theorem dataWeilRep_realIntegrated_piTensor (g : adelicUnitaryGroup E s)
    (v : InfinitePlace E → Fock.FockSpace s) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.realIntegrated s (Fock.piTensor s (InfinitePlace E) v) f) =
      W.realIntegrated s (Fock.piTensor s (InfinitePlace E) fun w ↦
          Fock.weilRep s (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g)) (v w))
        (W.dataWeilRep s h₄ h₇
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) f) := by
  rw [dataWeilRep_realIntegrated, fockBlockUnitary_apply, Fock.weilRep_piTensor]

end Tensor

end WeilData

end TauCeti
