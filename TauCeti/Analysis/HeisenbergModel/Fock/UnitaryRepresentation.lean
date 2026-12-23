/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.CompletionRepresentation
public import TauCeti.Analysis.HeisenbergModel.Fock.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil representation on the Bargmann space

Let $`\mathcal{B}` be the Bargmann space of entire functions on $`\iota \to \mathbb{C}`
({name}`TauCeti.Fock.bargmannSpace`) and $`\mathfrak{b} : \mathcal{F}(\varepsilon) \to \mathcal{B}`
the Bargmann map ({name}`TauCeti.Fock.bargmannL2`). The map $`\mathfrak{b}` carries the inner
product $`\langle\cdot, \cdot\rangle` of the Fock space to that of $`\mathcal{B}` and has dense
range. So every operator $`T` of $`\mathcal{F}(\varepsilon)` that preserves
$`\langle\cdot, \cdot\rangle` gives a bounded operator of $`\mathcal{B}`, the unique one sending
$`\mathfrak{b} v` to $`\mathfrak{b}(T v)`.

* The Heisenberg representation $`\varrho_{\mathcal{B}}` of $`\mathcal{B}` is the transport of the
  Heisenberg representation $`\varrho_{\mathcal{H}}` of the completion $`\mathcal{H}` of
  $`\mathcal{F}(\varepsilon)` along the unitary isomorphism $`\mathcal{H} \simeq \mathcal{B}`
  extending $`\mathfrak{b}`. Its operators $`\varrho_{\mathcal{B}}(y)` send $`\mathfrak{b} v` to
  $`\mathfrak{b} (\varrho(y) v)` and act on entire functions by
  $`(\varrho_{\mathcal{B}}(y) F)(z) = \exp\left(\sum_i \overline{\zeta(y)_i} z_i - |y|^2 / 2\right) F(z - \zeta(y))`,
  where $`\zeta` is the holomorphic coordinate map. The constant function $`\mathfrak{b} e = 1` is a
  vacuum vector of $`\varrho_{\mathcal{B}}`: $`\langle1, \varrho_{\mathcal{B}}(y) 1\rangle = e(y)`
  for the Gaussian $`e(y) = \exp(-|y|^2 / 2)`.
* The Weil operators $`\omega_{\varepsilon}(u)`, $`u \in U(\varepsilon)`, give a homomorphism
  $`\omega_{\mathcal{B}}` from $`U(\varepsilon)` to the unitary operators of $`\mathcal{B}`:
  $`\omega_{\mathcal{B}}(u^{-1})` is the adjoint of $`\omega_{\mathcal{B}}(u)` because
  $`\omega_{\varepsilon}(u^{-1})` is the adjoint of $`\omega_{\varepsilon}(u)` for
  $`\langle\cdot, \cdot\rangle`. It is continuous into the unitary group with the strong operator
  topology, since $`u \mapsto \mathfrak{b} (\omega_{\varepsilon}(u) v)` is continuous and the range
  of $`\mathfrak{b}` is dense. The unitary isomorphism $`U : \mathcal{H} \simeq \mathcal{B}` carries
  the Weil representation $`\omega_{\mathcal{H}}` of $`\mathcal{H}` to $`\omega_{\mathcal{B}}`:
  $`\omega_{\mathcal{B}}(u) U = U \omega_{\mathcal{H}}(u)`.
* $`\omega_{\mathcal{B}}(u) \varrho_{\mathcal{B}}(y) = \varrho_{\mathcal{B}}(u \cdot y) \omega_{\mathcal{B}}(u)`,
  and the coefficient of $`\omega_{\mathcal{B}}` at the vacuum $`\mathfrak{b} e = 1` is
  $`\langle1, \omega_{\mathcal{B}}(u) 1\rangle = \det(u_{--})^{-1}`, the inverse determinant of the
  block of $`u` on the coordinates of sign $`-1`.

## Main definitions

* {forward}`TauCeti.Fock.bargmannHeisenbergRep`: the Heisenberg representation
  $`\varrho_{\mathcal{B}}` on $`\mathcal{B}`, the transport of $`\varrho_{\mathcal{H}}`
  ({forward}`TauCeti.Fock.bargmannHeisenbergRep_eq_conj`).
* {forward}`TauCeti.Fock.bargmannWeilRep`: the unitary representation $`\omega_{\mathcal{B}}` of
  $`U(\varepsilon)` on $`\mathcal{B}`.
* {forward}`TauCeti.Fock.bargmannWeilStrongUnitary`: $`\omega_{\mathcal{B}}` with values in
  {name}`TauCeti.StrongUnitary` ℂ ℬ, over $`\mathbb{C}` and on $`\mathcal{B}`.

## Main results

* {forward}`TauCeti.Fock.bargmannHeisenbergRep_bargmannUnitary`,
  {forward}`TauCeti.Fock.bargmannUnitary_symm_bargmannHeisenbergRep`:
  $`\varrho_{\mathcal{B}}(y) (U f) = U (\varrho_{\mathcal{H}}(y) f)` and
  $`U^{-1} (\varrho_{\mathcal{B}}(y) F) = \varrho_{\mathcal{H}}(y) (U^{-1} F)` for
  $`U : \mathcal{H} \simeq \mathcal{B}`.
* {forward}`TauCeti.Fock.bargmannHeisenbergRep_bargmannL2`,
  {forward}`TauCeti.Fock.bargmannWeilRep_bargmannL2`:
  $`\varrho_{\mathcal{B}}(y) (\mathfrak{b} v) = \mathfrak{b} (\varrho(y) v)` and
  $`\omega_{\mathcal{B}}(u) (\mathfrak{b} v) = \mathfrak{b} (\omega_{\varepsilon}(u) v)`.
* {forward}`TauCeti.Fock.representative_bargmannHeisenbergRep`: the action of
  $`\varrho_{\mathcal{B}}(y)` on entire functions.
* {forward}`TauCeti.Fock.bargmannWeilRep_bargmannUnitary`:
  $`\omega_{\mathcal{B}}(u) (U f) = U (\omega_{\mathcal{H}}(u) f)`.
* {forward}`TauCeti.Fock.bargmannWeilRep_bargmannHeisenbergRep`:
  $`\omega_{\mathcal{B}}(u) \varrho_{\mathcal{B}}(y) = \varrho_{\mathcal{B}}(u \cdot y) \omega_{\mathcal{B}}(u)`.
* {forward}`TauCeti.Fock.continuous_bargmannWeilStrongUnitary`,
  {forward}`TauCeti.Fock.continuous_bargmannWeilRep_apply`: $`\omega_{\mathcal{B}}` is strongly
  continuous; $`u \mapsto \omega_{\mathcal{B}}(u) F` is continuous for every $`F`.
* {forward}`TauCeti.Fock.inner_bargmannL2_vacuum_bargmannHeisenbergRep`:
  $`\langle\mathfrak{b} e, \varrho_{\mathcal{B}}(y) (\mathfrak{b} e)\rangle = e(y)`.
* {forward}`TauCeti.Fock.inner_bargmannL2_vacuum_bargmannWeilRep`:
  $`\langle\mathfrak{b} e, \omega_{\mathcal{B}}(u) (\mathfrak{b} e)\rangle = \det(u_{--})^{-1}`.

## References

* The Bargmann space $`\mathcal{B}` and the map $`\mathfrak{b}` are those of the module
  {module}`TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace`, whose References give the
  source of the construction; the Weil representation $`\omega_{\varepsilon}` is that of
  {module}`TauCeti.Analysis.HeisenbergModel.WeilOperators`.
-/

public noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Fock

open ReproducingModel (innerSL heisenbergRep vacuum innerSL_vacuum)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Operators of $`\mathcal{B}` from operators of the Fock space -/

/-- Two bounded operators of the Bargmann space that agree on the range of $`\mathfrak{b}` are
equal. -/
private theorem continuousLinearMap_ext_bargmannL2 (ε : ι → ℤˣ)
    {A B : bargmannSpace ι →L[ℂ] bargmannSpace ι}
    (h : ∀ v : FockSpace ε, A (bargmannL2 ε v) = B (bargmannL2 ε v)) : A = B :=
  DFunLike.coe_injective <| denseRange_bargmannL2.equalizer A.continuous B.continuous (funext h)

/-- An operator of the Fock space that preserves $`\langle\cdot, \cdot\rangle` preserves the norm of
$`\mathfrak{b} v`.
-/
private theorem norm_bargmannL2_eq {T : FockSpace ε →L[ℂ] FockSpace ε}
    (hT : ∀ v, innerSL (T v) (T v) = innerSL v v) (v : FockSpace ε) :
    ‖bargmannL2 ε (T v)‖ = ‖bargmannL2 ε v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_bargmannL2,
    inner_bargmannL2, hT]

variable (ε) in
/-- The continuous extension to $`\mathcal{B}` of $`\mathfrak{b} v \mapsto \mathfrak{b}(T v)`. When
{lean}`T` preserves $`\langle\cdot, \cdot\rangle` it sends $`\mathfrak{b} v` to $`\mathfrak{b}(T v)`
({forward}`TauCeti.Fock.extendOp_bargmannL2`). -/
private def extendOp (T : FockSpace ε →L[ℂ] FockSpace ε) :
    bargmannSpace ι →L[ℂ] bargmannSpace ι :=
  ((bargmannL2 ε).comp T.toLinearMap).extendOfNorm (bargmannL2 ε)

/-- The extension of an operator {lean}`T` that preserves $`\langle\cdot, \cdot\rangle` sends
$`\mathfrak{b} v` to $`\mathfrak{b}(T v)`. -/
private theorem extendOp_bargmannL2 {T : FockSpace ε →L[ℂ] FockSpace ε}
    (hT : ∀ v, innerSL (T v) (T v) = innerSL v v) (v : FockSpace ε) :
    extendOp ε T (bargmannL2 ε v) = bargmannL2 ε (T v) :=
  LinearMap.extendOfNorm_eq denseRange_bargmannL2
    ⟨1, fun w ↦ by simpa using (norm_bargmannL2_eq hT w).le⟩ v

/-- If {lean}`S` is the adjoint of {lean}`T` for $`\langle\cdot, \cdot\rangle`, the extension of
{lean}`S` is the adjoint of that of {lean}`T`. -/
private theorem inner_extendOp {T S : FockSpace ε →L[ℂ] FockSpace ε}
    (hT : ∀ v, innerSL (T v) (T v) = innerSL v v) (hS : ∀ v, innerSL (S v) (S v) = innerSL v v)
    (hTS : ∀ v w, innerSL (T v) w = innerSL v (S w)) (f g : bargmannSpace ι) :
    ⟪extendOp ε T f, g⟫_ℂ = ⟪f, extendOp ε S g⟫_ℂ := by
  refine denseRange_bargmannL2 (ε := ε).induction_on
    (p := fun f ↦ ∀ g, ⟪extendOp ε T f, g⟫_ℂ = ⟪f, extendOp ε S g⟫_ℂ) f ?_ (fun v g ↦ ?_) g
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)
  refine denseRange_bargmannL2 (ε := ε).induction_on
    (p := fun g ↦ ⟪extendOp ε T (bargmannL2 ε v), g⟫_ℂ = ⟪bargmannL2 ε v, extendOp ε S g⟫_ℂ) g
    (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ ?_
  rw [extendOp_bargmannL2 hT, extendOp_bargmannL2 hS, inner_bargmannL2, inner_bargmannL2, hTS]

/-! ### The Heisenberg operators -/

variable (ε) in
/-- The _Heisenberg representation_ $`\varrho_{\mathcal{B}}` of the Bargmann space: the transport
$`y \mapsto U \varrho_{\mathcal{H}}(y) U^{-1}` of the Heisenberg representation
$`\varrho_{\mathcal{H}}` of the completion $`\mathcal{H}` of $`\mathcal{F}(\varepsilon)`
({name}`TauCeti.ReproducingModel.hilbertHeisenbergRep`) along the unitary isomorphism
$`U : \mathcal{H} \simeq \mathcal{B}` extending $`\mathfrak{b}`
({name}`TauCeti.Fock.bargmannUnitary`). Its operator $`\varrho_{\mathcal{B}}(y)` is the bounded
operator with $`\varrho_{\mathcal{B}}(y) (\mathfrak{b} v) = \mathfrak{b} (\varrho(y) v)`
({forward}`TauCeti.Fock.bargmannHeisenbergRep_bargmannL2`). -/
def bargmannHeisenbergRep : (heisenbergDatum ε).Representation (bargmannSpace ι) :=
  (ReproducingModel.hilbertHeisenbergRep (heisenbergDatum ε) (measure ι) (gaussian ι)).conj
    (bargmannUnitary ε)

/-- $`\varrho_{\mathcal{B}}` is the transport of the Heisenberg representation
$`\varrho_{\mathcal{H}}` of $`\mathcal{H}` along $`U : \mathcal{H} \simeq \mathcal{B}`. -/
theorem bargmannHeisenbergRep_eq_conj :
    bargmannHeisenbergRep ε =
      (ReproducingModel.hilbertHeisenbergRep (heisenbergDatum ε) (measure ι) (gaussian ι)).conj
        (bargmannUnitary ε) :=
  (rfl)

/-- The unitary isomorphism $`U : \mathcal{H} \simeq \mathcal{B}` intertwines the Heisenberg
operators: $`\varrho_{\mathcal{B}}(y) (U f) = U (\varrho_{\mathcal{H}}(y) f)`. -/
@[simp]
theorem bargmannHeisenbergRep_bargmannUnitary (y : ι → ℂ)
    (f : ReproducingModel.HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι)) :
    bargmannHeisenbergRep ε y (bargmannUnitary ε f) =
      bargmannUnitary ε (ReproducingModel.hilbertHeisenbergRep _ _ _ y f) := by
  simp [bargmannHeisenbergRep_eq_conj]

/-- The inverse of $`U : \mathcal{H} \simeq \mathcal{B}` intertwines the Heisenberg operators:
$`U^{-1} (\varrho_{\mathcal{B}}(y) F) = \varrho_{\mathcal{H}}(y) (U^{-1} F)`. -/
@[simp]
theorem bargmannUnitary_symm_bargmannHeisenbergRep (y : ι → ℂ) (f : bargmannSpace ι) :
    (bargmannUnitary ε).symm (bargmannHeisenbergRep ε y f) =
      ReproducingModel.hilbertHeisenbergRep _ _ _ y ((bargmannUnitary ε).symm f) := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← bargmannHeisenbergRep_bargmannUnitary,
    LinearIsometryEquiv.apply_symm_apply]

/-- $`\varrho_{\mathcal{B}}(y)` extends the Heisenberg operator $`\varrho(y)` of the Fock space:
$`\varrho_{\mathcal{B}}(y) (\mathfrak{b} v) = \mathfrak{b} (\varrho(y) v)`. -/
@[simp]
theorem bargmannHeisenbergRep_bargmannL2 (y : ι → ℂ) (v : FockSpace ε) :
    bargmannHeisenbergRep ε y (bargmannL2 ε v) = bargmannL2 ε (heisenbergRep y v) := by
  -- `ϱ_ℬ(y) (𝔟 v) = U (ϱ_ℋ(y) (U⁻¹ (𝔟 v)))`, with `U⁻¹ (𝔟 v) = j v` and `U (j w) = 𝔟 w`.
  simp [bargmannHeisenbergRep_eq_conj]

/-- *The Heisenberg operators on entire functions*: the entire representative of
$`\varrho_{\mathcal{B}}(y) F` is
$`z \mapsto \exp\left(\sum_i \overline{\zeta(y)_i} z_i - |y|^2 / 2\right) F(z - \zeta(y))`. -/
theorem representative_bargmannHeisenbergRep (y : ι → ℂ) (f : bargmannSpace ι) (z : ι → ℂ) :
    BargmannSpace.representative (bargmannHeisenbergRep ε y f) z =
      cexp (∑ i, conj (holomorphicCoord ε y i) * z i - (∑ i, (‖y i‖ : ℂ) ^ 2) / 2) *
        BargmannSpace.representative f (z - holomorphicCoord ε y) := by
  simp only [← BargmannSpace.evalCLM_apply]
  refine denseRange_bargmannL2 (ε := ε).induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  rw [bargmannHeisenbergRep_bargmannL2]
  simp only [BargmannSpace.evalCLM_apply, representative_bargmannL2, bargmann_heisenbergRep]

/-! ### The Weil representation -/

/-- The extension of $`\omega_{\varepsilon}(u)` sends $`\mathfrak{b} v` to
$`\mathfrak{b} (\omega_{\varepsilon}(u) v)`. -/
private theorem extendOp_weilRep_bargmannL2 (u : unitaryGroup ε) (v : FockSpace ε) :
    extendOp ε (weilRep ε u) (bargmannL2 ε v) = bargmannL2 ε (weilRep ε u v) :=
  extendOp_bargmannL2 (fun w ↦ ReproducingModel.innerSL_weilRep _ _ w w _) v

variable (ε) in
/-- The extensions of the Weil operators, as a homomorphism to the bounded operators of
$`\mathcal{B}`. -/
private def bargmannWeilRepCLM : unitaryGroup ε →* bargmannSpace ι →L[ℂ] bargmannSpace ι where
  toFun u := extendOp ε (weilRep ε u)
  map_one' := continuousLinearMap_ext_bargmannL2 ε fun v ↦ by
    rw [extendOp_weilRep_bargmannL2]
    simp
  map_mul' u u' := continuousLinearMap_ext_bargmannL2 ε fun v ↦ by
    rw [extendOp_weilRep_bargmannL2, map_mul]
    simp [ContinuousLinearMap.mul_def, extendOp_weilRep_bargmannL2]

/-- $`\omega_{\mathcal{B}}(u)` is the extension of $`\omega_{\varepsilon}(u)`. -/
private theorem bargmannWeilRepCLM_apply (u : unitaryGroup ε) :
    bargmannWeilRepCLM ε u = extendOp ε (weilRep ε u) := (rfl)

/-- The adjoint of $`\omega_{\mathcal{B}}(u)` is $`\omega_{\mathcal{B}}(u^{-1})`. -/
private theorem star_bargmannWeilRepCLM (u : unitaryGroup ε) :
    star (bargmannWeilRepCLM ε u) = bargmannWeilRepCLM ε u⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff,
    bargmannWeilRepCLM_apply, bargmannWeilRepCLM_apply]
  exact inner_extendOp (fun v ↦ ReproducingModel.innerSL_weilRep _ _ v v _)
    (fun v ↦ ReproducingModel.innerSL_weilRep _ _ v v _)
    (fun v w ↦ ReproducingModel.innerSL_weilRep_inv _ u v w _)

variable (ε) in
/-- The _Weil representation_ $`\omega_{\mathcal{B}}` of $`U(\varepsilon)` on the Bargmann space:
the homomorphism to the unitary operators of $`\mathcal{B}` with
$`\omega_{\mathcal{B}}(u) (\mathfrak{b} v) = \mathfrak{b} (\omega_{\varepsilon}(u) v)`
({forward}`TauCeti.Fock.bargmannWeilRep_bargmannL2`). -/
def bargmannWeilRep : unitaryGroup ε →* unitary (bargmannSpace ι →L[ℂ] bargmannSpace ι) :=
  (bargmannWeilRepCLM ε).codRestrict _ fun u ↦ by
    simp [Unitary.mem_iff, star_bargmannWeilRepCLM, ← map_mul]

/-- $`\omega_{\mathcal{B}}(u)` extends the Weil operator $`\omega_{\varepsilon}(u)` of the Fock
space: $`\omega_{\mathcal{B}}(u) (\mathfrak{b} v) = \mathfrak{b} (\omega_{\varepsilon}(u) v)`. -/
@[simp]
theorem bargmannWeilRep_bargmannL2 (u : unitaryGroup ε) (v : FockSpace ε) :
    (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) (bargmannL2 ε v) =
      bargmannL2 ε (weilRep ε u v) :=
  extendOp_weilRep_bargmannL2 u v

/-- The unitary isomorphism $`U : \mathcal{H} \simeq \mathcal{B}` intertwines the Weil operators:
$`\omega_{\mathcal{B}}(u) (U f) = U (\omega_{\mathcal{H}}(u) f)`. -/
@[simp]
theorem bargmannWeilRep_bargmannUnitary (u : unitaryGroup ε)
    (f : ReproducingModel.HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι)) :
    (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) (bargmannUnitary ε f) =
      bargmannUnitary ε
        ((ReproducingModel.hilbertWeilRep (multiplier ε) cocycle_multiplier u : _ →L[ℂ] _) f) := by
  refine ReproducingModel.denseRange_toHilbertCompletion.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp

/-- *The Weil operators move the Heisenberg operators*:
$`\omega_{\mathcal{B}}(u) \varrho_{\mathcal{B}}(y) = \varrho_{\mathcal{B}}(u \cdot y) \omega_{\mathcal{B}}(u)`.
-/
theorem bargmannWeilRep_bargmannHeisenbergRep (u : unitaryGroup ε) (y : ι → ℂ)
    (f : bargmannSpace ι) :
    (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι)
        (bargmannHeisenbergRep ε y f) =
      bargmannHeisenbergRep ε (u • y)
        ((bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) f) := by
  have h := continuousLinearMap_ext_bargmannL2 ε
    (A := (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) ∘L
      bargmannHeisenbergRep ε y)
    (B := bargmannHeisenbergRep ε (u • y) ∘L bargmannWeilRep ε u) fun v ↦ by
      simp [ReproducingModel.weilRep_heisenbergRep]
  exact DFunLike.congr_fun h f

/-! ### Strong continuity -/

variable (ε) in
/-- The Weil representation $`\omega_{\mathcal{B}}` as a homomorphism to the unitary group of
$`\mathcal{B}` with the strong operator topology. -/
def bargmannWeilStrongUnitary : unitaryGroup ε →* StrongUnitary ℂ (bargmannSpace ι) :=
  StrongUnitary.mulEquivUnitary.symm.toMonoidHom.comp (bargmannWeilRep ε)

/-- {lean}`bargmannWeilStrongUnitary ε u` acts as $`\omega_{\mathcal{B}}(u)`. -/
@[simp]
theorem bargmannWeilStrongUnitary_apply (u : unitaryGroup ε) (f : bargmannSpace ι) :
    bargmannWeilStrongUnitary ε u f =
      (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) f := by
  simp [bargmannWeilStrongUnitary]

/-- *The Weil representation of $`\mathcal{B}` is strongly continuous*: $`\omega_{\mathcal{B}}` is
continuous into the unitary group of $`\mathcal{B}` with the strong operator topology. -/
theorem continuous_bargmannWeilStrongUnitary : Continuous (bargmannWeilStrongUnitary ε) := by
  -- Orbits of unitaries are tested on the dense range of `𝔟`, where `‖𝔟 w‖ ≤ ‖w‖`.
  have hb : Continuous (bargmannL2 ε) :=
    AddMonoidHomClass.continuous_of_bound (bargmannL2 ε) 1 fun v ↦ by
      simpa using norm_bargmannL2_le v
  refine (StrongUnitary.continuous_iff_forall_continuous_of_dense
    (denseRange_bargmannL2 (ε := ε))).2 fun v ↦ ?_
  simp only [bargmannWeilStrongUnitary_apply, bargmannWeilRep_bargmannL2]
  exact hb.comp (continuous_weilRep.comp (continuous_id.prodMk continuous_const))

/-- Every orbit $`u \mapsto \omega_{\mathcal{B}}(u) F` of the Weil representation of $`\mathcal{B}`
is continuous. -/
theorem continuous_bargmannWeilRep_apply (f : bargmannSpace ι) :
    Continuous fun u : unitaryGroup ε ↦
      (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) f := by
  simpa using StrongUnitary.continuous_iff_forall_continuous.1
    (continuous_bargmannWeilStrongUnitary (ε := ε)) f

/-! ### The vacuum coefficient -/

/-- *The vacuum vector of the Bargmann space*: the constant function $`\mathfrak{b} e = 1` is a
vacuum vector of the Heisenberg operators of $`\mathcal{B}`,
$`\langle\mathfrak{b} e, \varrho_{\mathcal{B}}(y) (\mathfrak{b} e)\rangle = e(y)` for the Gaussian
$`e(y) = \exp(-|y|^2 / 2)`. -/
theorem inner_bargmannL2_vacuum_bargmannHeisenbergRep (y : ι → ℂ) :
    ⟪bargmannL2 ε (vacuum : FockSpace ε),
        bargmannHeisenbergRep ε y (bargmannL2 ε vacuum)⟫_ℂ = gaussian ι y := by
  -- `⟨e, ϱ(y) e⟩ = conj (e y)`, and `e` is real.
  rw [bargmannHeisenbergRep_bargmannL2, inner_bargmannL2,
    ReproducingModel.innerSL_heisenbergRep_vacuum_right]
  simpa using HeisenbergDatum.IsVacuum.conj_apply (heisenbergDatum ε) (measure ι) y

/-- *The vacuum coefficient of $`\omega_{\mathcal{B}}`*:
$`\langle\mathfrak{b} e, \omega_{\mathcal{B}}(u) (\mathfrak{b} e)\rangle = \det(u_{--})^{-1}`, where
$`u_{--}` is the block of {lean}`u` on the coordinates of sign $`-1`. The vector $`\mathfrak{b} e`
is the constant function $`1` ({name}`TauCeti.Fock.representative_bargmannL2`,
{name}`TauCeti.Fock.bargmann_vacuum`). -/
theorem inner_bargmannL2_vacuum_bargmannWeilRep (u : unitaryGroup ε) :
    ⟪bargmannL2 ε (vacuum : FockSpace ε),
        (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι)
          (bargmannL2 ε vacuum)⟫_ℂ =
      (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  rw [bargmannWeilRep_bargmannL2, inner_bargmannL2, innerSL_vacuum, weilRep_vacuum_apply_zero]

end TauCeti.Fock
