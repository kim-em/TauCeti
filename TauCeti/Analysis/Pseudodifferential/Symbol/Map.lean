/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Smoothing
import scripts.DocRoles

set_option doc.verso true

/-!
# Images of symbols under maps of the coefficient spaces

The image of a symbol under a continuous linear map of the coefficient spaces, such as conjugation
by isomorphisms of $`V` and $`W`, or the passage $`\mathcal{l} \circ a \circ e` to a scalar entry
({forward}`TauCeti.Symbol.entryMap`) and back ({forward}`TauCeti.Symbol.singleEntryMap`), has the
same order ({forward}`TauCeti.Symbol.map`), vanishes wherever the symbol does
({forward}`TauCeti.Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero`), and commutes with
raising the order ({forward}`TauCeti.Symbol.map_inclusion`) and with mixed, spatial and frequency
derivatives ({forward}`TauCeti.Symbol.mixedDeriv_map`, {forward}`TauCeti.Symbol.spatialDeriv_map`,
{forward}`TauCeti.Symbol.frequencyDeriv_map`). In particular, if every value of a symbol commutes
with an operator $`T`, so do the values of its derivatives
({forward}`TauCeti.Symbol.commute_coefficient_spatialDeriv`,
{forward}`TauCeti.Symbol.commute_coefficient_frequencyDeriv`). The entry map is the restriction of
scalars of a complex-linear map ({forward}`TauCeti.Symbol.entryMapL`,
{forward}`TauCeti.Symbol.entryMap_eq_restrictScalars`). The scalar entry
$`\mathcal{l} \circ T \circ e` of an operator $`T` has norm at most $`\|\mathcal{l}\| \|e\| \|T\|`
({forward}`TauCeti.Symbol.norm_entryMap_apply_le`). The entries along a basis of a matrix symbol
conjugated by the coordinates in that basis are its matrix entries
({forward}`TauCeti.Symbol.map_arrowCongr_map_entryMap_basis`).

The image of a symbol with estimates uniform in the position, or with compact spatial support, has
the same property ({forward}`TauCeti.Symbol.IsUniform.map`,
{forward}`TauCeti.Symbol.HasCompactSpatialSupport.map`), as does the image of a smoothing symbol
({forward}`TauCeti.Symbol.IsSmoothing.map`).

The product $`\psi(x) a(x, \xi)` of a symbol with a smooth function of the position
({forward}`TauCeti.Symbol.smulLeft`, with coefficient
{forward}`TauCeti.Symbol.coefficient_smulLeft`, and
{forward}`TauCeti.Symbol.coefficient_smulLeft_ofReal` for a real $`\psi`) is a symbol of the same
order, with compact spatial support when $`a` or $`\psi` has compact support
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.smulLeft`,
{forward}`TauCeti.Symbol.hasCompactSpatialSupport_smulLeft`), and smoothing when $`a` is smoothing
({forward}`TauCeti.Symbol.IsSmoothing.smulLeft`).
-/

public section

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W']

/-- The image $`x, \xi \mapsto \Phi (a(x, \xi))` of a symbol under a continuous linear map {lean}`Φ`
of the coefficient spaces is a symbol of the same order. For isomorphisms $`e_1` in
{lean}`V ≃L[ℂ] V'` and $`e_2` in {lean}`W ≃L[ℂ] W'`, conjugation
$`T \mapsto e_2 \circ T \circ e_1^{-1}` transports symbols with coefficients in {lean}`V →L[ℂ] W` to
symbols with coefficients in {lean}`V' →L[ℂ] W'`. -/
def map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m) : Symbol n V' W' m where
  coefficient := Φ ∘ a.coefficient
  contDiff_coefficient := Φ.contDiff.comp a.contDiff_coefficient
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := a.exists_bound K hK α β
    refine ⟨‖Φ‖ * C, by positivity, fun x hx ξ ↦ ?_⟩
    rw [Φ.mixedDeriv_comp_left a.contDiff_coefficient, mul_assoc]
    exact Φ.le_opNorm_of_le (hC x hx ξ)

@[simp]
theorem coefficient_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) : (a.map Φ).coefficient p = Φ (a.coefficient p) :=
  (rfl)

/-- The image under a continuous linear map of a difference of symbols is the difference of the
images. -/
@[simp]
protected theorem map_sub (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a b : Symbol n V W m) :
    (a - b).map Φ = a.map Φ - b.map Φ := by
  ext1
  funext p
  simp

/-- The image under a continuous linear map of a symbol vanishes wherever the symbol does. -/
theorem coefficient_map_eq_zero_of_coefficient_eq_zero (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))
    {a : Symbol n V W m} {p : CoordinateSpace n × CoordinateSpace n} (ha : a.coefficient p = 0) :
    (a.map Φ).coefficient p = 0 := by
  rw [coefficient_map, ha, map_zero]

/-- Taking the image under a continuous linear map commutes with raising the order. -/
@[simp]
theorem map_inclusion (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) {m' : ℝ} (h : m ≤ m')
    (a : Symbol n V W m) : (inclusion h a).map Φ = inclusion h (a.map Φ) := by
  ext1
  funext p
  simp [coefficient_inclusion]

/-- Mixed derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem mixedDeriv_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (a.map Φ).coefficient x ξ = Φ (mixedDeriv α β a.coefficient x ξ) :=
  Φ.mixedDeriv_comp_left a.contDiff_coefficient α β x ξ

/-- The coefficient of the symbol transported by conjugation $`T \mapsto e_2 \circ T \circ e_1^{-1}`
along isomorphisms {lean}`e₁ : V ≃L[ℂ] V'` and {lean}`e₂ : W ≃L[ℂ] W'` is the conjugated
coefficient. -/
theorem coefficient_map_arrowCongr (e₁ : V ≃L[ℂ] V') (e₂ : W ≃L[ℂ] W') (a : Symbol n V W m) :
    (a.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ)).coefficient =
      fun p ↦ e₁.arrowCongr e₂ (a.coefficient p) :=
  funext fun p ↦ by simp

/-- If {lean}`Φ` acts on the coefficients by $`T \mapsto L \circ T \circ K`, the coefficient of the
image symbol is $`L \circ a(x, \xi) \circ K`. -/
theorem coefficient_map_eq_comp_comp {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} (L : W →L[ℂ] W')
    (K : V' →L[ℂ] V) (hΦ : ∀ T, Φ T = L ∘L T ∘L K) (a : Symbol n V W m) :
    (a.map Φ).coefficient = fun p ↦ L ∘L a.coefficient p ∘L K :=
  funext fun p ↦ by rw [coefficient_map, hΦ]

/-- The complex-linear map $`T \mapsto \mathcal{l} \circ T \circ e` of coefficients, sending an
operator {lean}`V →L[ℂ] W` to the scalar entry determined by a vector $`e \in V` and a functional
{lean}`ℓ` on {lean}`W`. {forward}`TauCeti.Symbol.entryMap` is its restriction of scalars to
$`\mathbb{R}`, the form taken by {name}`TauCeti.Symbol.map`; lemmas stated for images under
complex-linear maps apply to it through {forward}`TauCeti.Symbol.entryMap_eq_restrictScalars`. -/
def entryMapL (ℓ : W →L[ℂ] ℂ) (e : V) : (V →L[ℂ] W) →L[ℂ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ ℂ W ℂ ℓ).comp
    ((ContinuousLinearMap.compL ℂ ℂ V W).flip (ContinuousLinearMap.toSpanSingleton ℂ e))

@[simp]
theorem entryMapL_apply (ℓ : W →L[ℂ] ℂ) (e : V) (T : V →L[ℂ] W) :
    entryMapL ℓ e T = ℓ ∘L T ∘L ContinuousLinearMap.toSpanSingleton ℂ e :=
  (rfl)

/-- The map $`T \mapsto \mathcal{l} \circ T \circ e` of coefficients, sending an operator
{lean}`V →L[ℂ] W` to the scalar entry determined by a vector $`e \in V` and a functional {lean}`ℓ`
on {lean}`W`. The image {forward_lean}`(a : Symbol n V W m).map (entryMap ℓ e)` of a symbol
is its scalar entry $`\mathcal{l} \circ a(x, \xi) \circ e`, through which a matrix-valued
quantization is computed componentwise. -/
def entryMap (ℓ : W →L[ℂ] ℂ) (e : V) : (V →L[ℂ] W) →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (entryMapL ℓ e).restrictScalars ℝ

/-- The entry map is the restriction of scalars of the complex-linear
{name}`TauCeti.Symbol.entryMapL`. -/
theorem entryMap_eq_restrictScalars (ℓ : W →L[ℂ] ℂ) (e : V) :
    entryMap ℓ e = (entryMapL ℓ e).restrictScalars ℝ :=
  (rfl)

@[simp]
theorem entryMap_apply (ℓ : W →L[ℂ] ℂ) (e : V) (T : V →L[ℂ] W) :
    entryMap ℓ e T = ℓ ∘L T ∘L ContinuousLinearMap.toSpanSingleton ℂ e :=
  (rfl)

/-- The scalar entry $`\mathcal{l} \circ T \circ e` of an operator {lean}`T` has norm at most
$`\|\mathcal{l}\| \|e\| \|T\|`. -/
theorem norm_entryMap_apply_le (ℓ : W →L[ℂ] ℂ) (e : V) (T : V →L[ℂ] W) :
    ‖entryMap ℓ e T‖ ≤ ‖ℓ‖ * ‖e‖ * ‖T‖ := by
  rw [entryMap_apply]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc, mul_comm ‖e‖]
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]

/-- The entries along a basis {lean}`f` of {lean}`V` of a matrix symbol {lean}`a`, conjugated by the
coordinates in {lean}`f`, are the matrix entries of {lean}`a`. -/
theorem map_arrowCongr_map_entryMap_basis {ι : Type*} [Fintype ι] [FiniteDimensional ℂ V]
    (f : Module.Basis ι ℂ V) (a : Symbol n (ι → ℂ) (ι → ℂ) m) (l k : ι) :
    (a.map ((f.equivFunL.symm.arrowCongr f.equivFunL.symm).toContinuousLinearMap.restrictScalars
        ℝ)).map (entryMap (f.coord l).toContinuousLinearMap (f k)) =
      a.map (entryMap ((Pi.basisFun ℂ ι).coord l).toContinuousLinearMap (Pi.basisFun ℂ ι k)) := by
  classical
  have hc (v : ι → ℂ) (k : ι) : f.repr (f.equivFunL.symm v) k = v k :=
    congrFun (f.equivFunL.apply_symm_apply v) k
  have hk : f.equivFunL (f k) = Pi.single k 1 := by
    ext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  refine Symbol.ext (funext fun p ↦ ContinuousLinearMap.ext fun c ↦ ?_)
  simp [hc, hk]

/-- The map $`T \mapsto w \circ T \circ K` of coefficients, placing a scalar entry $`T` in
{lean}`ℂ →L[ℂ] ℂ` into {lean}`V →L[ℂ] W` along a functional {lean}`K` on {lean}`V` and a vector
$`w \in W`; in the opposite direction to {name}`TauCeti.Symbol.entryMap`. Summing the images
{forward_lean}`(a : Symbol n ℂ ℂ m).map (singleEntryMap K w)` of scalar symbols over dual bases
assembles a matrix-valued symbol from its entries. -/
def singleEntryMap (K : V →L[ℂ] ℂ) (w : W) : (ℂ →L[ℂ] ℂ) →L[ℝ] (V →L[ℂ] W) :=
  ((ContinuousLinearMap.compL ℂ V ℂ W (ContinuousLinearMap.toSpanSingleton ℂ w)).comp
    ((ContinuousLinearMap.compL ℂ V ℂ ℂ).flip K)).restrictScalars ℝ

@[simp]
theorem singleEntryMap_apply (K : V →L[ℂ] ℂ) (w : W) (T : ℂ →L[ℂ] ℂ) :
    singleEntryMap K w T = ContinuousLinearMap.toSpanSingleton ℂ w ∘L T ∘L K :=
  (rfl)

theorem HasCompactSpatialSupport.map {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : (a.map Φ).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ ↦ coefficient_map_eq_zero_of_coefficient_eq_zero Φ (hKa x hx ξ)⟩

theorem IsSmoothing.map {a : Symbol n V W m} (ha : a.IsSmoothing)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : (a.map Φ).IsSmoothing :=
  isSmoothing_iff.2 fun m' ↦ (isSmoothing_iff.1 ha m').elim fun b hb ↦
    ⟨b.map Φ, congrArg (Φ ∘ ·) hb⟩

/-- Spatial derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem spatialDeriv_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m) (j : Fin n) :
    spatialDeriv j (a.map Φ) = (spatialDeriv j a).map Φ :=
  Symbol.ext (funext fun ⟨x, ξ⟩ ↦ by
    rw [coefficient_spatialDeriv, coefficient_map, coefficient_spatialDeriv]
    exact Φ.coordinateDeriv_comp_left [j] ((a.contDiff_coefficient_slice ξ).of_le (by simp)) x)

/-- Frequency derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem frequencyDeriv_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m)
    (j : Fin n) : frequencyDeriv j (a.map Φ) = (frequencyDeriv j a).map Φ :=
  Symbol.ext (funext fun ⟨x, ξ⟩ ↦ by
    rw [coefficient_frequencyDeriv, coefficient_map, coefficient_frequencyDeriv]
    exact Φ.coordinateDeriv_comp_left [j]
      ((a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) ξ)

/-- If every value of a symbol commutes with an operator {lean}`T`, its images under right and left
composition with {lean}`T` agree. -/
theorem map_compL_flip_eq_map_compL {a : Symbol n V V m} {T : V →L[ℂ] V}
    (h : ∀ p, Commute (a.coefficient p) T) :
    a.map (((ContinuousLinearMap.compL ℂ V V V).flip T).restrictScalars ℝ) =
      a.map ((ContinuousLinearMap.compL ℂ V V V T).restrictScalars ℝ) :=
  Symbol.ext (funext fun p ↦ by simpa [← ContinuousLinearMap.mul_def] using (h p).eq)

private theorem commute_of_coefficient_map_compL_flip_eq {a : Symbol n V V m} {T : V →L[ℂ] V}
    {p : CoordinateSpace n × CoordinateSpace n}
    (h : (a.map (((ContinuousLinearMap.compL ℂ V V V).flip T).restrictScalars ℝ)).coefficient p =
      (a.map ((ContinuousLinearMap.compL ℂ V V V T).restrictScalars ℝ)).coefficient p) :
    Commute (a.coefficient p) T := by simpa [commute_iff_eq, ContinuousLinearMap.mul_def] using h

/-- If every value of a symbol commutes with an operator {lean}`T`, so does every value of its
spatial derivatives. -/
theorem commute_coefficient_spatialDeriv {a : Symbol n V V m} {T : V →L[ℂ] V}
    (h : ∀ p, Commute (a.coefficient p) T) (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    Commute ((spatialDeriv j a).coefficient p) T :=
  commute_of_coefficient_map_compL_flip_eq (by
    rw [← spatialDeriv_map, ← spatialDeriv_map, map_compL_flip_eq_map_compL h])

/-- If every value of a symbol commutes with an operator {lean}`T`, so does every value of its
frequency derivatives. -/
theorem commute_coefficient_frequencyDeriv {a : Symbol n V V m} {T : V →L[ℂ] V}
    (h : ∀ p, Commute (a.coefficient p) T) (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    Commute ((frequencyDeriv j a).coefficient p) T :=
  commute_of_coefficient_map_compL_flip_eq (by
    rw [← frequencyDeriv_map, ← frequencyDeriv_map, map_compL_flip_eq_map_compL h])

/-- The image of a symbol with estimates uniform in the position under a continuous linear map of
the coefficient spaces again has estimates uniform in the position. -/
theorem IsUniform.map {a : Symbol n V W m} (ha : a.IsUniform)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : (a.map Φ).IsUniform := by
  refine isUniform_iff.2 fun α β ↦ ?_
  obtain ⟨C, hC0, hC⟩ := isUniform_iff.1 ha α β
  refine ⟨‖Φ‖ * C, by positivity, fun x ξ ↦ ?_⟩
  rw [mixedDeriv_map, mul_assoc]
  exact Φ.le_opNorm_of_le (hC x ξ)

end Map

section SmulLeft

open scoped ContDiff

/-- The product $`\psi(x) a(x, \xi)` of a symbol {lean}`a` with a smooth scalar function {lean}`ψ`
of the position, a symbol of the same order as {lean}`a`: the composition with the symbol of
multiplication by {lean}`ψ`. -/
def smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : Symbol n V W m) :
    Symbol n V W m :=
  inclusion (zero_add m).le
    ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp a)

@[simp]
theorem coefficient_smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (a : Symbol n V W m) (p : CoordinateSpace n × CoordinateSpace n) :
    (smulLeft hψ a).coefficient p = ψ p.1 • a.coefficient p := by
  simp [smulLeft, coefficient_inclusion, ContinuousLinearMap.smul_comp]

/-- {name}`TauCeti.Symbol.coefficient_smulLeft` for a real smooth function {lean}`ψ`, viewed in
$`\mathbb{C}`: the coefficient of $`\psi(x) a(x, \xi)` is the real multiple
$`\psi(x) \cdot a(x, \xi)`. -/
theorem coefficient_smulLeft_ofReal {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ)) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (smulLeft hψ a).coefficient p = ψ p.1 • a.coefficient p := by
  simp [Complex.coe_smul]

/-- Multiplying by a smooth function of the position commutes with raising the order. -/
@[simp]
theorem smulLeft_inclusion {m' : ℝ} (h : m ≤ m') {ψ : CoordinateSpace n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (a : Symbol n V W m) :
    smulLeft hψ (inclusion h a) = inclusion h (smulLeft hψ a) :=
  Symbol.ext (funext fun p ↦ by simp [coefficient_inclusion])

/-- Multiplying a symbol with compact spatial support by a smooth function of the position keeps
compact spatial support. -/
theorem HasCompactSpatialSupport.smulLeft {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    (Symbol.smulLeft hψ a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by simp [hKa x hx ξ]⟩

/-- Multiplying any symbol by a compactly supported smooth function of the position gives a symbol
with compact spatial support. -/
theorem hasCompactSpatialSupport_smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (a : Symbol n V W m) :
    (smulLeft hψ a).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2
    ⟨tsupport ψ, hψc, fun x hx ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩

/-- Multiplying a smoothing symbol by a smooth function of the position keeps it smoothing. -/
theorem IsSmoothing.smulLeft {a : Symbol n V W m} (ha : a.IsSmoothing)
    {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) : (Symbol.smulLeft hψ a).IsSmoothing :=
  (ha.comp_left _).inclusion _

end SmulLeft

end Symbol

end TauCeti
