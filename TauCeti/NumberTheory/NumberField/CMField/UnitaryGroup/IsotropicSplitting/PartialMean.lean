/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficients along the centre of a radical, and partial means

Let $`E` be a CM field, $`V` and $`V_0` hermitian spaces with adelic frames of signs $`s` and $`s_0`
({name}`TauCeti.FramedHermitianSpace`) and $`G(s)` the adelic unitary group.

Let $`D` be a rational isotropic splitting of $`V` over $`V_0` along $`p`, with adelic frame $`k`.
Means are over adelic matrices modulo matrices over $`E` ({name}`AddSubgroup.quotientMean`).

* For $`M \in M_p(\mathbb{A})`, $`z_D(M) = 1 + k (M - M^*) k^* \varepsilon`
  ({name}`TauCeti.IsotropicSplitting.adelicCenter`, from
  {module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting`) is the element
  of the centre of the unipotent radical of the stabiliser of $`k` that is, in each component, the
  shear by $`M - M^*`.
* The *Fourier coefficient* of $`f` along $`D` at $`T \in M_p(E)`
  ({forward}`TauCeti.IsotropicSplitting.centerCoeff`) is
  $`f_{D,T}(g) = \operatorname{mean}_{M \in M_p(\mathbb{A}) / M_p(E)} \psi(\operatorname{tr}(T M)) f(z_D(M) g)`,
  with $`\psi` the standard additive character of the adeles.
* For a column $`u` of the core $`V_0` over $`E` and an adelic row $`a`, the *line shift*
  $`n_u(a) = n(x_0^{-1} u a, 0)` ({name}`TauCeti.IsotropicSplitting.adelicLineShift`, from the same
  file) is the adelic unipotent element with core displacement $`u a`. For isotropic $`u` it fixes
  $`u` and moves a partner $`v` with $`u^* J_0 v = 1` to $`v + k a^*`.
* The *partial mean* along $`u` ({forward}`TauCeti.IsotropicSplitting.partialMean`) is
  $`f^+(g) = \operatorname{mean}_{b \in M_{1 \times p}(\mathbb{A}) / M_{1 \times p}(E)} f_{D,T}(n_u(b) g)`,
  and the *shifted mean* ({forward}`TauCeti.IsotropicSplitting.shiftedMean`) is
  $`a \mapsto f^+(n_v(a) g)`. Exchanging $`u` and $`v` gives $`f^-` and its shifted mean.

The hyperbolic plane spanned by isotropic $`u` and $`v` lies in the core of $`D`, as for
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.LineShift")}`TauCeti.IsotropicSplitting.lineShift`.
In grh-lean the shifts are built instead from a splitting off this plane composed with a splitting
of its complement: its $`n_-(b)`, moving $`v` to $`v - k b^*`, is $`n_u(-b)`, and its $`n_+(a)`,
moving $`u` to $`u - k a^*`, is $`n_v(-a)` for $`v^* J_0 u = 1`. So its $`f^+` is the partial mean
here, and its $`\varphi^+_g(a)` is the shifted mean at $`-a`.

## Main results

Let $`f` be continuous and left invariant under the rational points $`\Gamma_V`.

* {forward}`TauCeti.IsotropicSplitting.centerCoeff_adelicCenter_mul`: $`f_{D,T}(z_D(N) g)` is
  $`\psi(tr(-T N)) f_{D,T}(g)`, and {forward}`TauCeti.IsotropicSplitting.continuous_centerCoeff`:
  $`f_{D,T}` is continuous.
* {forward}`TauCeti.IsotropicSplitting.centerCoeff_mul_of_mem_rationalPoints`: rational points
  commuting with the centre, for instance the line shifts by rows over $`E`
  ({forward}`TauCeti.IsotropicSplitting.centerCoeff_adelicLineShift_mul`), do not change $`f_{D,T}`.

Let moreover $`u`, $`v` be isotropic with $`u^* J_0 v = 1`, and $`\det T \ne 0`.

* {forward}`TauCeti.IsotropicSplitting.centerCoeff_eq_mul_of_shiftedMean_eq_smul`: if
  $`\varphi^+_{g'} = c \varphi^+_g`, then $`f_{D,T}(n_u(b) n_v(a) g') = c f_{D,T}(n_u(b) n_v(a) g)`
  for all adelic rows $`a`, $`b`, and
  {forward}`TauCeti.IsotropicSplitting.shiftedMean_symm_eq_smul`: $`\varphi^-_{g'} = c \varphi^-_g`.
* {forward}`TauCeti.IsotropicSplitting.centerCoeff_eq_zero_of_shiftedMean_eq_zero`,
  {forward}`TauCeti.IsotropicSplitting.shiftedMean_symm_eq_zero`: if $`\varphi^+_g = 0`, then
  $`f_{D,T}(g) = 0` and $`\varphi^-_g = 0`.

## Attribution

The definitions follow New.Space.Splitting.partialMean and New.Space.Splitting.shiftedMean in
[grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean),
and New.Space.Splitting.centreCoeff in
[grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean),
of grh-lean at revision [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1)
(lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
where the adele ring is a single ring; here the archimedean and finite components are separate. The
laws of the coefficients and partial means follow New.Space.Splitting.centreCoeff_radicalCentre_mul,
New.Space.Splitting.centreCoeff_rat_mul, New.Space.Splitting.continuous_centreCoeff,
New.Space.Splitting.shiftedMean_rat_add,
New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul,
New.Space.Splitting.shiftedMean_symm_eq_smul,
New.Space.Splitting.centreCoeff_eq_zero_of_shiftedMean_eq_zero and
[New.Space.Splitting.shiftedMean\_symm\_eq\_zero][CentreCoefficients-699] in
[src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean)
of leanprover-community/riemann-hypothesis at revision
[bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6) (Apache
2.0), which descends from grh-lean.

[CentreCoefficients-699]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean#L699
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}

namespace IsotropicSplitting

variable {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### Fourier coefficients along the centre of the radical -/

/-- The *Fourier coefficient* of {lean}`f` along the centre of the radical of {lean}`D` at
$`T \in M_p(E)`: $`f_{D,T}(g)` is the mean over $`M \in M_p(\mathbb{A}) / M_p(E)` of
$`\psi(tr(T M)) f(z_D(M) g)`, with $`\psi` the standard additive character of the adeles of
{lean}`E`. -/
def centerCoeff (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) : ℂ :=
  (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun M ↦
    (GlobalNumberFields.adeleAddChar E
        ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
      f (D.adelicCenter M * g)

/-- The definition of the Fourier coefficient $`f_{D,T}`. -/
theorem centerCoeff_def (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f g =
      (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun M ↦
        (GlobalNumberFields.adeleAddChar E
            ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
          f (D.adelicCenter M * g) :=
  (rfl)

/-! ### Partial means -/

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The *partial mean* $`f^+(g)` along a column {lean}`u` of the core: the mean, over the adelic
rows $`b` modulo the rows over {lean}`E`, of the coefficient $`f_{D,T}(n_u(b) g)`. The case of
interest is an isotropic {lean}`u`. -/
def partialMean (u : Matrix n₀ Unit E) (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) : ℂ :=
  (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
    D.centerCoeff T f (D.adelicLineShift hj u b * g)

/-- The definition of the partial mean $`f^+`. -/
theorem partialMean_def (u : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    D.partialMean hj u T f g =
      (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
        D.centerCoeff T f (D.adelicLineShift hj u b * g) :=
  (rfl)

/-- The *shifted mean* $`f^+(n_v(a) g)` of an adelic row {lean}`a`, where $`f^+` is the partial mean
along {lean}`u` and $`n_v` the line shift along a second column {lean}`v` of the core; for isotropic
{lean}`u` and {lean}`v` with $`v^* J_0 u = 1` it is $`\varphi^+_g(-a)` in the conventions of
grh-lean. -/
def shiftedMean (u v : Matrix n₀ Unit E) (T : Matrix p p E) (f : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) : ℂ :=
  D.partialMean hj u T f (D.adelicLineShift hj v a * g)

/-- The definition of the shifted mean $`a \mapsto f^+(n_v(a) g)`. -/
theorem shiftedMean_def (u v : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.shiftedMean hj u v T f g a = D.partialMean hj u T f (D.adelicLineShift hj v a * g) :=
  (rfl)

/-- At the zero row the shifted mean is the partial mean. -/
@[simp]
theorem shiftedMean_zero (u v : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    D.shiftedMean hj u v T f g 0 = D.partialMean hj u T f g := by
  rw [shiftedMean_def, adelicLineShift_zero, one_mul]

/-! ### Laws of the Fourier coefficients along the centre

In this section $`f` is continuous and left invariant under the rational points $`\Gamma_V`, and
$`\psi(T, M)` stands for $`\psi(tr(T M))`, the standard adelic character of the trace pairing
{name}`GlobalNumberFields.matrixProdTracePairing`. -/

open GlobalNumberFields

variable {f : adelicUnitaryGroup E s → ℂ} (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
include hΓ

/-- The integrand $`M \mapsto \psi(T, M) f(z_D(M) g)` of the coefficient $`f_{D,T}(g)` is invariant
under the matrices over {lean}`E`. -/
private theorem centerCoeff_integrand_add (T : Matrix p p E) (g : adelicUnitaryGroup E s)
    (M h : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (hh : h ∈ principalMatrixProdSubgroup E p p) :
    (adeleAddChar E (matrixProdTracePairing T (M + h)) : ℂ) * f (D.adelicCenter (M + h) * g) =
      adeleAddChar E (matrixProdTracePairing T M) * f (D.adelicCenter M * g) := by
  rw [adeleAddChar_matrixProdTracePairing_add_of_mem T M hh]
  obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hh
  rw [add_comm, adelicCenter_add, mul_assoc, hΓ _ (D.adelicCenter_mem_rationalPoints q)]

/-- *Translation by the centre.* $`f_{D,T}(z_D(N) g) = \psi(-T, N) f_{D,T}(g)`. -/
theorem centerCoeff_adelicCenter_mul (T : Matrix p p E)
    (N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (D.adelicCenter N * g) =
      adeleAddChar E (matrixProdTracePairing (-T) N) * D.centerCoeff T f g := by
  have hF := D.centerCoeff_integrand_add hΓ T g
  simp only [centerCoeff_def, ← matrixProdTracePairing_apply]
  conv_rhs => rw [← AddSubgroup.quotientMean_comp_add_left _ (fun M h hh ↦ hF M h hh) N,
    ← smul_eq_mul, ← AddSubgroup.quotientMean_smul]
  congr with M
  have hψ : adeleAddChar E (matrixProdTracePairing (-T) N) *
      adeleAddChar E (matrixProdTracePairing T (N + M)) =
        adeleAddChar E (matrixProdTracePairing T M) := by
    rw [matrixProdTracePairing_neg, map_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
      inv_mul_cancel_left]
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← hψ, Circle.coe_mul, add_comm N,
    adelicCenter_add, mul_assoc]

/-- *Rational points commuting with the centre.* For a rational point {lean}`γ` commuting with every
$`z_D(M)`, $`f_{D,T}(\gamma g) = f_{D,T}(g)`. -/
theorem centerCoeff_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) (hcomm : ∀ M, Commute (D.adelicCenter M) γ)
    (T : Matrix p p E) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (γ * g) = D.centerCoeff T f g := by
  rw [centerCoeff_def, centerCoeff_def]
  congr with M
  rw [← mul_assoc, (hcomm M).eq, mul_assoc, hΓ γ hγ]

/-- A line shift by a row over {lean}`E` does not change the coefficient:
$`f_{D,T}(n_v(r) g) = f_{D,T}(g)`. -/
theorem centerCoeff_adelicLineShift_mul (v : Matrix n₀ Unit E) (r : Matrix Unit p E)
    (T : Matrix p p E) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (D.adelicLineShift hj v (r.map (algebraMap E _), r.map (algebraMap E _)) *
      g) = D.centerCoeff T f g :=
  D.centerCoeff_mul_of_mem_rationalPoints hΓ (D.adelicLineShift_mem_rationalPoints hj v r)
    (fun M ↦ by rw [adelicLineShift_def]; exact D.commute_adelicCenter_adelicUnipotent hj ..) T g

variable (hf : Continuous f)
include hf

/-- The coefficient $`f_{D,T}` is continuous. -/
theorem continuous_centerCoeff (T : Matrix p p E) : Continuous (D.centerCoeff T f) := by
  refine (AddSubgroup.continuous_quotientMean _
    (F := fun g M ↦ (adeleAddChar E (matrixProdTracePairing T M) : ℂ) * f (D.adelicCenter M * g))
    (fun g ↦ D.centerCoeff_integrand_add hΓ T g) ?_).congr fun g ↦ ?_
  · exact ((continuous_coe_adeleAddChar_matrixProdTracePairing T).comp continuous_snd).mul
      (hf.comp ((D.continuous_adelicCenter.comp continuous_snd).mul continuous_fst))
  · simp only [centerCoeff_def, matrixProdTracePairing_apply]

/-! ### Laws of the partial means

In this section $`u` and $`v` are isotropic columns of the core with $`u^* J_0 v = 1`, $`f^+` is the
partial mean along $`u` and $`\varphi^+_g(a) = f^+(n_v(a) g)` its shifted mean; exchanging $`u` and
$`v` gives $`f^-` and $`\varphi^-_g`. -/

variable {u v : Matrix n₀ Unit E} (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0)
  (huv : uᴴ * V₀.gram * v = 1)

omit hf in
include hu in
/-- $`b \mapsto f_{D,T}(n_u(b) y)` is invariant under the rows over {lean}`E`. -/
private theorem centerCoeff_adelicLineShift_add (T : Matrix p p E) (y : adelicUnitaryGroup E s)
    (b h : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (hh : h ∈ principalMatrixProdSubgroup E Unit p) :
    D.centerCoeff T f (D.adelicLineShift hj u (b + h) * y) =
      D.centerCoeff T f (D.adelicLineShift hj u b * y) := by
  obtain ⟨r, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hh
  rw [add_comm, D.adelicLineShift_add hj hu, mul_assoc, D.centerCoeff_adelicLineShift_mul hj hΓ]

/-- $`b \mapsto f_{D,T}(n_u(b) y)` is continuous. -/
private theorem continuous_centerCoeff_adelicLineShift_mul (T : Matrix p p E)
    (y : adelicUnitaryGroup E s) :
    Continuous fun b ↦ D.centerCoeff T f (D.adelicLineShift hj u b * y) :=
  (D.continuous_centerCoeff hΓ hf T).comp ((D.continuous_adelicLineShift hj u).mul continuous_const)

omit hf in
include hu hv huv in
/-- For a row {lean}`r` over {lean}`E`, $`\varphi^+_g(r + a)` is the Fourier coefficient at
$`-T r^*` of $`b \mapsto f_{D,T}(n_u(b) n_v(a) g)`. -/
private theorem shiftedMean_rat_add (T : Matrix p p E) (g : adelicUnitaryGroup E s)
    (r : Matrix Unit p E) (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.shiftedMean hj u v T f g ((r.map (algebraMap E _), r.map (algebraMap E _)) + a) =
      (principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
        (adeleAddChar E (matrixProdTracePairing (-(T * rᴴ)) b) : ℂ) *
          D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) := by
  have hvu : vᴴ * V₀.gram * u = 1 := by
    simpa [conjTranspose_mul, Matrix.mul_assoc, V₀.isHermitian_gram.eq] using
      congrArg conjTranspose huv
  rw [shiftedMean_def, partialMean_def, D.adelicLineShift_add hj hv]
  congr with b
  rw [← mul_assoc, ← mul_assoc,
    D.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul hj hv hu hvu]
  simp only [mul_assoc]
  rw [D.centerCoeff_adelicCenter_mul hΓ, D.centerCoeff_adelicLineShift_mul hj hΓ]
  congr 3
  simp only [matrixProdTracePairing_apply, ← conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.neg_mul]

include hu hv huv

/-- *The coefficients follow the shifted means.* Let {lean}`det T ≠ 0` and
$`\varphi^+_{g'} = c \varphi^+_g`. Then $`f_{D,T}(n_u(b) n_v(a) g') = c f_{D,T}(n_u(b) n_v(a) g)`
for all adelic rows {lean}`a` and {lean}`b`. -/
theorem centerCoeff_eq_mul_of_shiftedMean_eq_smul {T : Matrix p p E} (hT : T.det ≠ 0)
    {g g' : adelicUnitaryGroup E s} {c : ℂ}
    (h : D.shiftedMean hj u v T f g' = c • D.shiftedMean hj u v T f g)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g')) =
      c * D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) := by
  set F : adelicUnitaryGroup E s → Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E] →
      ℂ := fun x b ↦ D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * x))
  have hper (x : adelicUnitaryGroup E s) :
      ∀ b, ∀ h ∈ principalMatrixProdSubgroup E Unit p, F x (b + h) = F x b :=
    fun b h hh ↦ D.centerCoeff_adelicLineShift_add hj hΓ hu T _ b h hh
  have hcont (x : adelicUnitaryGroup E s) : Continuous (F x) :=
    D.continuous_centerCoeff_adelicLineShift_mul hj hΓ hf T _
  -- all Fourier coefficients of `F g'` are `c` times those of `F g`, since `T` is invertible
  have hsmul := eq_smul_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_smul
    (hcont g') (hcont g) (hper g') (hper g) (c := c) fun R ↦ by
      obtain ⟨r, rfl⟩ : ∃ r : Matrix Unit p E, -(T * rᴴ) = R :=
        ⟨-(T⁻¹ * R)ᴴ, by simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT.isUnit]⟩
      simp only [smul_eq_mul]
      rw [← D.shiftedMean_rat_add hj hΓ hu hv huv, ← D.shiftedMean_rat_add hj hΓ hu hv huv, h,
        Pi.smul_apply, smul_eq_mul]
  exact congrFun hsmul b

/-- *The shifted means pass to the opposite side.* Let {lean}`det T ≠ 0` and
$`\varphi^+_{g'} = c \varphi^+_g`. Then $`\varphi^-_{g'} = c \varphi^-_g`. -/
theorem shiftedMean_symm_eq_smul {T : Matrix p p E} (hT : T.det ≠ 0)
    {g g' : adelicUnitaryGroup E s} {c : ℂ}
    (h : D.shiftedMean hj u v T f g' = c • D.shiftedMean hj u v T f g) :
    D.shiftedMean hj v u T f g' = c • D.shiftedMean hj v u T f g := by
  funext b
  -- exchanging the two shifts multiplies the coefficient by a character not depending on the point
  have hpoint (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
      D.centerCoeff T f (D.adelicLineShift hj v a * (D.adelicLineShift hj u b * g')) =
        c * D.centerCoeff T f (D.adelicLineShift hj v a * (D.adelicLineShift hj u b * g)) := by
    simp only [← mul_assoc, D.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul hj hu hv huv]
    simp only [mul_assoc, D.centerCoeff_adelicCenter_mul hΓ,
      D.centerCoeff_eq_mul_of_shiftedMean_eq_smul hj hΓ hf hu hv huv hT h, mul_left_comm c]
  simp only [shiftedMean_def, partialMean_def, Pi.smul_apply, hpoint]
  rw [← AddSubgroup.quotientMean_smul, Pi.smul_def]
  simp only [smul_eq_mul]

/-- If {lean}`det T ≠ 0` and $`\varphi^+_g = 0`, then $`f_{D,T}(g) = 0`. -/
theorem centerCoeff_eq_zero_of_shiftedMean_eq_zero {T : Matrix p p E} (hT : T.det ≠ 0)
    {g : adelicUnitaryGroup E s} (h : D.shiftedMean hj u v T f g = 0) :
    D.centerCoeff T f g = 0 := by
  simpa using D.centerCoeff_eq_mul_of_shiftedMean_eq_smul hj hΓ hf hu hv huv hT (g := g) (g' := g)
    (c := 0) (by simp [h]) 0 0

/-- If {lean}`det T ≠ 0` and $`\varphi^+_g = 0`, then $`\varphi^-_g = 0`. -/
theorem shiftedMean_symm_eq_zero {T : Matrix p p E} (hT : T.det ≠ 0)
    {g : adelicUnitaryGroup E s} (h : D.shiftedMean hj u v T f g = 0) :
    D.shiftedMean hj v u T f g = 0 := by
  simpa using D.shiftedMean_symm_eq_smul hj hΓ hf hu hv huv hT (g := g) (g' := g) (c := 0)
    (by simp [h])

end IsotropicSplitting

end TauCeti
