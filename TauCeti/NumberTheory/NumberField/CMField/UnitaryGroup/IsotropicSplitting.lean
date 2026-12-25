/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Transfer
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.LineShift
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.IsotropicSplitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Adelic frames of a rational isotropic splitting

Let $`E` be a CM field, $`V = (J, x)` and $`V_0 = (J_0, x_0)` hermitian spaces with adelic frames of
signs $`s` and $`s_0` ({name}`TauCeti.FramedHermitianSpace`), and $`D = (k, l, \iota)` a rational
isotropic splitting of $`J` over $`J_0` along $`p` ({name}`TauCeti.IsotropicSplitting`), that is a
Witt decomposition $`E^n = l E^p \oplus \iota E^{n_0} \oplus k E^p` with dual isotropic frames $`k`,
$`l` and $`\iota^* J \iota = J_0`.

Read in the adelic frames, $`D` becomes a splitting of the standard forms: its *adelic frames* are
$`x^{-1} k`, $`x^{-1} l` and $`x^{-1} \iota x_0`, which split $`\operatorname{diag}(s)` over
$`\operatorname{diag}(s_0)` at the infinite places
({forward}`TauCeti.IsotropicSplitting.infiniteSplitting`) and $`1_n` over $`1_{n_0}` at the finite
places ({forward}`TauCeti.IsotropicSplitting.finiteSplitting`). Their Levi and unipotent elements
give elements of the adelic unitary group $`G(s)`:

* the *adelic Levi element* $`m(a, g_0)` ({forward}`TauCeti.IsotropicSplitting.adelicLevi`), for
  $`a \in \operatorname{GL}_p(\mathbb{A})` and $`g_0 \in G(s_0)`, acting by $`a` on the adelic frame
  $`k`, by $`g_0` on the core and by $`(a^{-1})^*` on the adelic frame $`l`;
* the *adelic unipotent element* $`n(c, b)` ({forward}`TauCeti.IsotropicSplitting.adelicUnipotent`),
  for adelic matrices $`c` and $`b`, fixing the adelic frame $`k`.
* the element $`z_D(M) = 1 + k (M - M^*) k^* \varepsilon`
  ({forward}`TauCeti.IsotropicSplitting.adelicCenter`) of the centre of the unipotent radical, for
  $`M \in M_p(\mathbb{A})`: in each component the shear by $`M - M^*`;
* the *line shift* $`n_u(a) = n(x_0^{-1} u a, 0)`
  ({forward}`TauCeti.IsotropicSplitting.adelicLineShift`), for a column $`u` of the core $`V_0` over
  $`E` and an adelic row $`a`: the adelic unipotent element with core displacement $`u a`. For
  isotropic $`u` it fixes $`u` and moves a partner $`v` with $`u^* J_0 v = 1` to $`v + k a^*`.

Here $`\operatorname{GL}_p(\mathbb{A})` and the adelic matrices are written by their archimedean and
finite components.

## Main results

* {forward}`TauCeti.IsotropicSplitting.infiniteSplitting_kCoord` and its five companions: the
  coordinates of the adelic frames are the rational coordinates read through the frames,
  $`\operatorname{kCoord}(x)`, $`\operatorname{lCoord}(x)` and
  $`x_0^{-1} \iota\operatorname{Coord}(x)`.
* {forward}`TauCeti.IsotropicSplitting.adelicLevi_eq_rationalEmbedding`: for rational $`a` and a
  rational point $`g_0 = x_0^{-1} \gamma x_0`, the adelic Levi element is the rational point
  $`x^{-1} m(a, \gamma) x`, so it lies in $`\Gamma_V`
  ({forward}`TauCeti.IsotropicSplitting.adelicLevi_mem_rationalPoints`).
* {forward}`TauCeti.IsotropicSplitting.adelicUnipotent_eq_rationalEmbedding`: for rational $`c` and
  $`b`, the adelic unipotent element of $`(x_0^{-1} c, b)` is the rational point
  $`x^{-1} n(c, b) x`, so it lies in $`\Gamma_V`
  ({forward}`TauCeti.IsotropicSplitting.adelicUnipotent_mem_rationalPoints`).
* {forward}`TauCeti.IsotropicSplitting.adelicUnipotent_mul_adelicUnipotent`: the group law
  $`n(c, b) n(c', b') = n(c + c', b + j c^* \varepsilon c' + b')` of the adelic unipotent elements,
  $`\varepsilon` the standard form $`\varepsilon = (\operatorname{diag}(s_0), 1_{n_0})`.
* {forward}`TauCeti.IsotropicSplitting.commutatorElement_adelicLevi_scalar_adelicUnipotent`: for
  $`r \in E^\times`, $`[m(r, 1), n(c, b)] = n(r^* c, r r^* b) n(-c, -b)`.
* {forward}`TauCeti.IsotropicSplitting.adelicCenter_add`: $`z_D(M + N) = z_D(M) z_D(N)`.
* {forward}`TauCeti.IsotropicSplitting.adelicCenter_eq_adelicUnipotent_smul`:
  $`z_D(M) = n(0, -2 j M)`.
* {forward}`TauCeti.IsotropicSplitting.adelicLineShift_mem_rationalPoints`: the line shift by a row
  over $`E` lies in $`\Gamma_V`.
* {forward}`TauCeti.IsotropicSplitting.adelicCenter_eq_adelicUnipotent`:
  $`z_D(M) = n(0, -j (M - M^*))`, so $`z_D(M)` commutes with every $`n(c, b)`
  ({forward}`TauCeti.IsotropicSplitting.commute_adelicCenter_adelicUnipotent`) and is a rational
  point for $`M` over $`E` ({forward}`TauCeti.IsotropicSplitting.adelicCenter_mem_rationalPoints`).
* {forward}`TauCeti.IsotropicSplitting.adelicLineShift_add`: $`n_u(a + a') = n_u(a) n_u(a')` for
  isotropic $`u`, and
  {forward}`TauCeti.IsotropicSplitting.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul`: for
  isotropic $`u`, $`v` with $`u^* J_0 v = 1`, $`n_v(b) n_u(a) = z_D(a^* b) n_u(a) n_v(b)`.

## Attribution

The adelic frames and the rationality statements follow the source's adelic frame kAdelic, its
adelic frame lAdelic, its adelic frame iAdelic, its Levi homomorphism levi, its unipotent element
radicalElement, its lemma that Levi elements are rational points and its lemma that unipotent
radical elements are rational points in the file
[src/Lib/Weil/MixedModel/IsotropicSplitting.lean][IsotropicSplitting] of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the adele
ring is a single ring; here the archimedean and finite components are treated separately, through
the base change and pullback of splittings. The centre element and the line shifts follow the
source's centre element radicalCentre in
[grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean][IwasawaDecomposition] and the source's line
shift lineShift in
[grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean][CentreCoefficients], of grh-lean at
revision [72fead1][grhlean-72fead1]. The exchange of line shifts follows the source's lemma
exchanging two line shifts in
[src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean][CentreCoefficients] of
leanprover-community/riemann-hypothesis at revision
[bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6) (Apache
2.0), which descends from grh-lean.

## References

* M.-A. Knus, _Quadratic and Hermitian forms over rings_ (1991), the Witt decomposition of a
  hermitian space.

[IsotropicSplitting]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/MixedModel/IsotropicSplitting.lean
[IwasawaDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean
[CentreCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### The adelic frames -/

/-- The *archimedean adelic frames* of a rational splitting {lean}`D` of {lean}`V` over {lean}`V₀`:
the frames $`x_{\infty}^{-1} k`, $`x_{\infty}^{-1} l` and the core embedding
$`x_{\infty}^{-1} \iota {x_0}_{\infty}`, a splitting of $`\operatorname{diag}(s)` over
$`\operatorname{diag}(s_0)` over the infinite adeles. -/
def infiniteSplitting :
    IsotropicSplitting (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
      (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) p :=
  (D.map (f := algebraMap E (InfiniteAdeleRing E)) fun r ↦ algebraMap_star_comm r).pullback
    V.star_mul_gram_mul_fst V₀.star_mul_gram_mul_fst

/-- The *finite adelic frames* of a rational splitting {lean}`D` of {lean}`V` over {lean}`V₀`: the
frames $`x_f^{-1} k`, $`x_f^{-1} l` and the core embedding $`x_f^{-1} \iota {x_0}_f`, a splitting of
$`1_n` over $`1_{n_0}` over the finite adeles. -/
def finiteSplitting : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) p :=
  (D.map (f := algebraMap E 𝔸ᶠ[E]) fun r ↦ algebraMap_star_comm r).pullback
    V.star_mul_gram_mul_snd V₀.star_mul_gram_mul_snd

@[simp]
theorem infiniteSplitting_k :
    D.infiniteSplitting.k =
      (V.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ * D.k.map (algebraMap E _) := by
  rw [infiniteSplitting, pullback_k, map_k]

@[simp]
theorem infiniteSplitting_l :
    D.infiniteSplitting.l =
      (V.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ * D.l.map (algebraMap E _) := by
  rw [infiniteSplitting, pullback_l, map_l]

@[simp]
theorem infiniteSplitting_ι :
    D.infiniteSplitting.ι = (V.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ *
      (D.ι.map (algebraMap E _) * (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))) := by
  rw [infiniteSplitting, pullback_ι, map_ι]

@[simp]
theorem finiteSplitting_k :
    D.finiteSplitting.k = (V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * D.k.map (algebraMap E _) := by
  rw [finiteSplitting, pullback_k, map_k]

@[simp]
theorem finiteSplitting_l :
    D.finiteSplitting.l = (V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * D.l.map (algebraMap E _) := by
  rw [finiteSplitting, pullback_l, map_l]

@[simp]
theorem finiteSplitting_ι :
    D.finiteSplitting.ι = (V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ *
      (D.ι.map (algebraMap E _) * (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
  rw [finiteSplitting, pullback_ι, map_ι]

/-! The coordinates of the adelic frames are the rational coordinates read through the frames. They
are not {attr}`@[simp]`: the frame coordinates are the normal form of the adelic coordinate vectors
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors")}`TauCeti.IsotropicSplitting.kCoordVec`),
whose lemmas rest on the duality of the frames with their own coordinates. -/

/-- The coordinate along {name}`k` of the archimedean adelic frames is
$`\operatorname{kCoord}(x_{\infty})`. -/
theorem infiniteSplitting_kCoord :
    D.infiniteSplitting.kCoord =
      D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  rw [infiniteSplitting, pullback_kCoord, map_kCoord]

/-- The coordinate along {name}`l` of the archimedean adelic frames is
$`\operatorname{lCoord}(x_{\infty})`. -/
theorem infiniteSplitting_lCoord :
    D.infiniteSplitting.lCoord =
      D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  rw [infiniteSplitting, pullback_lCoord, map_lCoord]

/-- The coordinate along the core of the archimedean adelic frames is
$`x_{0,\infty}^{-1} \iota\operatorname{Coord}(x_\infty)`. -/
theorem infiniteSplitting_ιCoord :
    D.infiniteSplitting.ιCoord = (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
      D.ιCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  rw [infiniteSplitting, pullback_ιCoord, map_ιCoord]

/-- The coordinate along {name}`k` of the finite adelic frames is $`\operatorname{kCoord}(x_f)`. -/
theorem finiteSplitting_kCoord :
    D.finiteSplitting.kCoord = D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  rw [finiteSplitting, pullback_kCoord, map_kCoord]

/-- The coordinate along {name}`l` of the finite adelic frames is $`\operatorname{lCoord}(x_f)`. -/
theorem finiteSplitting_lCoord :
    D.finiteSplitting.lCoord = D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  rw [finiteSplitting, pullback_lCoord, map_lCoord]

/-- The coordinate along the core of the finite adelic frames is
$`x_{0,f}^{-1} \iota\operatorname{Coord}(x_f)`. -/
theorem finiteSplitting_ιCoord :
    D.finiteSplitting.ιCoord = (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ *
      D.ιCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  rw [finiteSplitting, pullback_ιCoord, map_ιCoord]

/-! ### Adelic Levi elements -/

/-- The *adelic Levi homomorphism*
$`m \colon \operatorname{GL}_p(\mathbb{A}) \times G(s_0) \to G(s)` of a rational splitting:
$`m(a, g_0)` acts by $`a` on the adelic frame {name}`k`, by $`g_0` on the core and by $`(a^{-1})^*`
on the adelic frame {name}`l`. Here $`a \in \operatorname{GL}_p(\mathbb{A})` is given by its
archimedean and finite components. -/
def adelicLevi :
    (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀ →* adelicUnitaryGroup E s :=
  let M := (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀
  let a : M →* GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] := MonoidHom.fst _ _
  let g₀ : M →* adelicUnitaryGroup E s₀ := MonoidHom.snd _ _
  let mInf := D.infiniteSplitting.levi.comp
    (((MonoidHom.fst _ _).comp a).prod ((adelicUnitaryGroup.infinitePart E s₀).comp g₀))
  let mFin := (MulEquiv.subgroupCongr unitaryGroupOf_one).toMonoidHom.comp
    (D.finiteSplitting.levi.comp (((MonoidHom.snd _ _).comp a).prod
      ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm).toMonoidHom.comp
        ((adelicUnitaryGroup.finitePart E s₀).comp g₀))))
  (Subgroup.prodEquiv _ _).symm.toMonoidHom.comp (mInf.prod mFin)

/-- The archimedean component of the adelic Levi element of $`((a_{\infty}, a_f), g_0)` is the Levi
element of $`(a_{\infty}, {g_0}_{\infty})` for the archimedean adelic frames. -/
@[simp]
theorem adelicLevi_fst (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    (D.adelicLevi x : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.levi (x.1.1, adelicUnitaryGroup.infinitePart E s₀ x.2) :=
  (rfl)

/-- The finite component of the adelic Levi element of $`((a_{\infty}, a_f), g_0)` is the Levi
element of $`(a_f, {g_0}_f)` for the finite adelic frames, $`{g_0}_f` read in the unitary group of
$`1_{n_0}`. -/
@[simp]
theorem adelicLevi_snd (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    (D.adelicLevi x : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.levi (x.1.2, MulEquiv.subgroupCongr unitaryGroupOf_one.symm
        (adelicUnitaryGroup.finitePart E s₀ x.2)) :=
  (rfl)

/-- *Rational Levi elements are rational points.* For $`a \in \operatorname{GL}_p(E)` and
$`\gamma \in U(J_0)(E^+)`, the adelic Levi element of $`(a, x_0^{-1} \gamma x_0)` is the image
$`x^{-1} m(a, \gamma) x` of the Levi element of the rational splitting. -/
theorem adelicLevi_eq_rationalEmbedding (a : GL p E) (γ : unitaryGroupOf V₀.gram) :
    D.adelicLevi ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a,
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a), V₀.rationalEmbedding γ) =
      V.rationalEmbedding (D.levi (a, γ)) := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [adelicLevi_fst, infiniteSplitting, val_levi_pullback (g₀ := ⟨_, map_mem_unitaryGroupOf
      (fun r ↦ algebraMap_star_comm r) γ.property⟩),
      val_levi_map _ _ _ (GeneralLinearGroup.val_map_apply _ _)]
    · simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]
    · simp only [FramedHermitianSpace.infinitePart_rationalEmbedding,
        FramedHermitianSpace.coe_infiniteRationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]
  · rw [adelicLevi_snd, finiteSplitting, val_levi_pullback (g₀ := ⟨_, map_mem_unitaryGroupOf
      (fun r ↦ algebraMap_star_comm r) γ.property⟩),
      val_levi_map _ _ _ (GeneralLinearGroup.val_map_apply _ _)]
    · simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]
    · simp only [FramedHermitianSpace.finitePart_rationalEmbedding, MulEquiv.subgroupCongr_apply,
        FramedHermitianSpace.coe_finiteRationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]

/-- *Rational Levi elements lie in $`\Gamma_V`*: for $`a \in \operatorname{GL}_p(E)` and
$`g_0 \in \Gamma_{V_0}`, the adelic Levi element of $`(a, g_0)` is a rational point of {lean}`V`. -/
theorem adelicLevi_mem_rationalPoints (a : GL p E) {g₀ : adelicUnitaryGroup E s₀}
    (hg₀ : g₀ ∈ V₀.rationalPoints) :
    D.adelicLevi ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a,
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a), g₀) ∈ V.rationalPoints := by
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range] at hg₀ ⊢
  obtain ⟨γ, rfl⟩ := hg₀
  exact ⟨_, (D.adelicLevi_eq_rationalEmbedding a γ).symm⟩

/-- The adelic Levi element $`m(a, g_0)` depends continuously on $`(a, g_0)`. -/
@[fun_prop]
theorem continuous_adelicLevi :
    Continuous fun x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀ ↦
      D.adelicLevi x := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact ((D.infiniteSplitting.continuous_levi.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((adelicUnitaryGroup.continuous_infinitePart s₀).comp continuous_snd))).subtypeVal).congr
      fun x ↦ (D.adelicLevi_fst x).symm
  · have hfin : Continuous fun g₀ : adelicUnitaryGroup E s₀ ↦
        (MulEquiv.subgroupCongr (unitaryGroupOf_one (R := 𝔸ᶠ[E]) (n := n₀)).symm)
          (adelicUnitaryGroup.finitePart E s₀ g₀) :=
      ((Subgroup.continuous_inclusion (unitaryGroupOf_one (R := 𝔸ᶠ[E]) (n := n₀)).ge).comp
        (adelicUnitaryGroup.continuous_finitePart s₀)).congr fun g₀ ↦
        Subtype.ext (by simp only [Function.comp_apply, Subgroup.coe_inclusion,
          MulEquiv.subgroupCongr_apply])
    exact ((D.finiteSplitting.continuous_levi.comp
      ((continuous_snd.comp continuous_fst).prodMk (hfin.comp continuous_snd))).subtypeVal).congr
      fun x ↦ (D.adelicLevi_snd x).symm

/-! ### Adelic unipotent elements -/

variable {j : Eˣ}
  (hj : star (j : E) = -j)

/-- The *adelic unipotent element* $`n(c, b)` of a rational splitting, for adelic matrices
$`c \in M_{n_0 \times p}(\mathbb{A})` and $`b \in M_p(\mathbb{A})` given by their archimedean and
finite components: in each component the unipotent element of the adelic frames, which fixes the
adelic frame {name}`k`. Here {lean}`j` is a unit of {lean}`E` with {lean}`star j = -j`, read in the
infinite and in the finite adeles, and {lean}`(⅟2 : InfiniteAdeleRing E)` is the inverse of two
transported from {lean}`E` to both ({name}`NumberField.InfiniteAdeleRing.instInvertibleTwo`,
{name}`IsDedekindDomain.FiniteAdeleRing.instInvertibleTwo`). Only $`b + b^{H}` matters,
componentwise; see {name}`TauCeti.IsotropicSplitting.unipotent_eq_unipotent_iff`. -/
def adelicUnipotent (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) : adelicUnitaryGroup E s :=
  (Subgroup.prodEquiv _ _).symm
    (D.infiniteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 b.1,
      MulEquiv.subgroupCongr unitaryGroupOf_one
        (D.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 b.2))

/-- The archimedean component of the adelic unipotent element of $`(c, b)` is the unipotent element
of $`(c_{\infty}, b_{\infty})` for the archimedean adelic frames. -/
@[simp]
theorem adelicUnipotent_fst (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicUnipotent hj c b : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 b.1 :=
  (rfl)

/-- The finite component of the adelic unipotent element of $`(c, b)` is the unipotent element of
$`(c_f, b_f)` for the finite adelic frames. -/
@[simp]
theorem adelicUnipotent_snd (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicUnipotent hj c b : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 b.2 :=
  (rfl)

/-- *The group law of the adelic unipotent elements*:
$`n(c, b) n(c', b') = n(c + c', b + j c^* \varepsilon c' + b')`, where $`\varepsilon` is
$`\operatorname{diag}(s_0)` at the infinite places and $`1_{n_0}` at the finite places. -/
theorem adelicUnipotent_mul_adelicUnipotent
    (c c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b b' : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c b * D.adelicUnipotent hj c' b' =
      D.adelicUnipotent hj (c + c')
        (b.1 + algebraMap E (InfiniteAdeleRing E) j •
            (c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c'.1) + b'.1,
          b.2 + algebraMap E 𝔸ᶠ[E] j • (c.2ᴴ * c'.2) + b'.2) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [Subgroup.coe_mul, Prod.fst_mul, adelicUnipotent_fst]
    have h := congrArg Subtype.val (D.infiniteSplitting.unipotent_mul_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 c'.1 b.1 b'.1)
    simp only [Units.coe_map, MonoidHom.coe_ofClass] at h
    exact h
  · simp only [Subgroup.coe_mul, Prod.snd_mul, adelicUnipotent_snd]
    have h := congrArg Subtype.val (D.finiteSplitting.unipotent_mul_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 c'.2 b.2 b'.2)
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Matrix.mul_one] at h
    exact h

/-- The adelic unipotent element with zero parameters is the identity. -/
@[simp]
theorem adelicUnipotent_zero_zero : D.adelicUnipotent hj 0 0 = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd, Prod.fst_zero, Prod.snd_zero,
      unipotent_zero_zero, Subgroup.coe_one, Prod.fst_one, Prod.snd_one]

/-- Inversion negates both parameters of an adelic unipotent element. -/
theorem adelicUnipotent_inv
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicUnipotent hj c b)⁻¹ = D.adelicUnipotent hj (-c) (-b) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [Subgroup.coe_inv, Prod.fst_inv, Prod.snd_inv, adelicUnipotent_fst,
      adelicUnipotent_snd, Prod.fst_neg, Prod.snd_neg] <;>
    simp only [← Subgroup.coe_inv, unipotent_inv]

/-- Two adelic unipotent elements agree exactly when their core parameters and the Hermitian
parts of their second parameters agree componentwise. -/
theorem adelicUnipotent_eq_adelicUnipotent_iff
    {c c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    {b b' : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]} :
    D.adelicUnipotent hj c b = D.adelicUnipotent hj c' b' ↔
      c = c' ∧ b.1 + b.1ᴴ = b'.1 + b'.1ᴴ ∧ b.2 + b.2ᴴ = b'.2 + b'.2ᴴ := by
  rw [Subtype.ext_iff, Prod.ext_iff]
  simp only [adelicUnipotent_fst, adelicUnipotent_snd, Subtype.val_inj,
    unipotent_eq_unipotent_iff, Prod.ext_iff]
  tauto

/-- Adelic Levi elements normalize adelic unipotent elements by changing their parameters
componentwise: $`m(a, g_0) n(c, b) m(a, g_0)^{-1} = n(g_0 c a^{H}, a b a^{H})`. -/
theorem adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicLevi x * D.adelicUnipotent hj c b * (D.adelicLevi x)⁻¹ =
      D.adelicUnipotent hj
        (((x.2 : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).1 : Matrix n₀ n₀ _) * c.1 *
            (x.1.1 : Matrix p p _)ᴴ,
          ((x.2 : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ _) * c.2 *
            (x.1.2 : Matrix p p _)ᴴ)
        ((x.1.1 : Matrix p p _) * b.1 * (x.1.1 : Matrix p p _)ᴴ,
          (x.1.2 : Matrix p p _) * b.2 * (x.1.2 : Matrix p p _)ᴴ) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
      Prod.snd_inv, adelicLevi_fst, adelicLevi_snd, adelicUnipotent_fst, adelicUnipotent_snd] <;>
    simp only [← Subgroup.coe_mul, ← Subgroup.coe_inv, levi_mul_unipotent_mul_inv_levi] <;>
    simp only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart]

open scoped commutatorElement in
/-- *The commutator of a scalar Levi element with a unipotent element*: for $`r \in E^\times`, the
commutator of the adelic Levi element $`m(r, 1)` with $`n(c, b)` is $`n(r^* c, r r^* b) n(-c, -b)`.
-/
theorem commutatorElement_adelicLevi_scalar_adelicUnipotent (r : Eˣ)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    ⁅D.adelicLevi ((GeneralLinearGroup.scalar p
        (Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom r),
        GeneralLinearGroup.scalar p (Units.map (algebraMap E 𝔸ᶠ[E]).toMonoidHom r)), 1),
      D.adelicUnipotent hj c b⁆ =
      D.adelicUnipotent hj (algebraMap E (InfiniteAdeleRing E) (star (r : E)) • c.1,
          algebraMap E 𝔸ᶠ[E] (star (r : E)) • c.2)
        (algebraMap E (InfiniteAdeleRing E) ((r : E) * star (r : E)) • b.1,
          algebraMap E 𝔸ᶠ[E] ((r : E) * star (r : E)) • b.2) * D.adelicUnipotent hj (-c) (-b) := by
  rw [commutatorElement_def, D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi,
    D.adelicUnipotent_inv]
  congr 2 <;> simp only [GeneralLinearGroup.coe_scalar, Units.coe_map,
      RingHom.coe_toMonoidHom, scalar_apply, diagonal_conjTranspose,
      OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mul,
      Prod.ext_iff] <;>
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      ← algebraMap_star_comm, map_mul] <;> ring

/-- *Rational unipotent elements are rational points.* For matrices {lean}`c` and {lean}`b` over
{lean}`E`, the adelic unipotent element of $`(x_0^{-1} c, b)` is the image $`x^{-1} n(c, b) x` of
the unipotent element of the rational splitting. -/
theorem adelicUnipotent_eq_rationalEmbedding (c : Matrix n₀ p E) (b : Matrix p p E) :
    D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _))
        (b.map (algebraMap E _), b.map (algebraMap E _)) =
      V.rationalEmbedding (D.unipotent hj c b) := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [adelicUnipotent_fst, infiniteSplitting, val_unipotent_pullback,
      val_unipotent_map _ _ hj]
    simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
      GeneralLinearGroup.val_map_apply]
  · rw [adelicUnipotent_snd, finiteSplitting, val_unipotent_pullback, val_unipotent_map _ _ hj]
    simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
      GeneralLinearGroup.val_map_apply]

/-- *Rational unipotent elements lie in $`\Gamma_V`*: for matrices {lean}`c` and {lean}`b` over
{lean}`E`, the adelic unipotent element of $`(x_0^{-1} c, b)` is a rational point of {lean}`V`. -/
theorem adelicUnipotent_mem_rationalPoints (c : Matrix n₀ p E) (b : Matrix p p E) :
    D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _))
        (b.map (algebraMap E _), b.map (algebraMap E _)) ∈ V.rationalPoints := by
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range]
  exact ⟨_, (D.adelicUnipotent_eq_rationalEmbedding hj c b).symm⟩

/-! ### The centre of the unipotent radical -/

/-- The element $`z_D(M) = 1 + k (M - M^*) k^* \varepsilon` of the centre of the unipotent radical
of the stabiliser of the adelic frame {name}`k`, for $`M \in M_p(\mathbb{A})` given by its
archimedean and finite components: in each component the shear by the skew-hermitian matrix
$`M - M^*`. -/
def adelicCenter (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup E s :=
  (Subgroup.prodEquiv _ _).symm
    (D.infiniteSplitting.shear (M.1 - M.1ᴴ) (by simp [neg_sub]),
      MulEquiv.subgroupCongr unitaryGroupOf_one
        (D.finiteSplitting.shear (M.2 - M.2ᴴ) (by simp [neg_sub])))

/-- The archimedean component of $`z_D(M)` is the shear by $`M_{\infty} - M_{\infty}^*` for the
archimedean adelic frames. -/
@[simp]
theorem adelicCenter_fst (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicCenter M : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.shear (M.1 - M.1ᴴ) (by simp [neg_sub]) :=
  (rfl)

/-- The finite component of $`z_D(M)` is the shear by $`M_f - M_f^*` for the finite adelic
frames. -/
@[simp]
theorem adelicCenter_snd (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicCenter M : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.shear (M.2 - M.2ᴴ) (by simp [neg_sub]) :=
  (rfl)

/-- $`z_D(0)` is the identity. -/
@[simp]
theorem adelicCenter_zero : D.adelicCenter 0 = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp

/-- $`z_D` is additive: $`z_D(M + N) = z_D(M) z_D(N)`, componentwise the group law of the
shears. -/
theorem adelicCenter_add (M N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter (M + N) = D.adelicCenter M * D.adelicCenter N := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst, adelicCenter_fst, adelicCenter_fst,
      ← Subgroup.coe_mul, shear_mul_shear]
    congr 2
    simp only [Prod.fst_add, conjTranspose_add]
    abel
  · rw [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd, adelicCenter_snd, adelicCenter_snd,
      ← Subgroup.coe_mul, shear_mul_shear]
    congr 2
    simp only [Prod.snd_add, conjTranspose_add]
    abel

/-- The central element $`z_D(M)`, the shear by $`M - M^*`, is the unipotent element $`n(0, -2 j M)`
for $`j \in E^x` with $`j^* = -j`: only the hermitian part of the second parameter of {lean}`n`
matters. -/
theorem adelicCenter_eq_adelicUnipotent_smul
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter M = D.adelicUnipotent hj 0
      (algebraMap E (InfiniteAdeleRing E) (-(2 * j)) • M.1,
        algebraMap E 𝔸ᶠ[E] (-(2 * j)) • M.2) := by
  have hc : D.adelicCenter M = D.adelicUnipotent hj 0
      (-(algebraMap E (InfiniteAdeleRing E) j • (M.1 - M.1ᴴ)),
        -(algebraMap E 𝔸ᶠ[E] j • (M.2 - M.2ᴴ))) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [adelicCenter_fst, adelicUnipotent_fst,
        shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.fst_zero]
    · rw [adelicCenter_snd, adelicUnipotent_snd,
        shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.snd_zero]
  rw [hc, adelicUnipotent_eq_adelicUnipotent_iff]
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp only [conjTranspose_smul, conjTranspose_neg, conjTranspose_sub,
      conjTranspose_conjTranspose, ← algebraMap_star_comm, star_neg, star_mul, hj, star_ofNat,
      map_neg, map_mul, map_ofNat] <;>
    module

/-! ### Line shifts -/

/-- The *line shift* $`n_u(a)` along a column {lean}`u` of the core {lean}`V₀`, for an adelic row
$`a \in M_{1 \times p}(\mathbb{A})`: the adelic unipotent element $`n(x_0^{-1} u a, 0)` with core
displacement $`u a`, read in the adelic frame $`x_0` of {lean}`V₀`. -/
def adelicLineShift (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) : adelicUnitaryGroup E s :=
  D.adelicUnipotent hj
    ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * a.1,
      (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * a.2) 0

/-- The definition of the line shift $`n_u(a) = n(x_0^{-1} u a, 0)`. -/
theorem adelicLineShift_def (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u a = D.adelicUnipotent hj
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * a.1,
        (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * a.2) 0 :=
  (rfl)

/-- The line shift by the zero row is the identity. -/
@[simp]
theorem adelicLineShift_zero (u : Matrix n₀ Unit E) : D.adelicLineShift hj u 0 = 1 := by
  simp [adelicLineShift_def, ← Prod.zero_eq_mk]

/-- The line shift by a row over {lean}`E` is a rational point. -/
theorem adelicLineShift_mem_rationalPoints (u : Matrix n₀ Unit E) (r : Matrix Unit p E) :
    D.adelicLineShift hj u (r.map (algebraMap E _), r.map (algebraMap E _)) ∈
      V.rationalPoints := by
  have h := D.adelicUnipotent_mem_rationalPoints hj (u * r) 0
  simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero _), ← Matrix.mul_assoc] at h
  simpa [adelicLineShift_def, ← Prod.zero_eq_mk] using h

/-! ### The centre and the line shifts, together -/

/-- $`z_D(M)` is the adelic unipotent element $`n(0, -j(M - M^*))`. -/
theorem adelicCenter_eq_adelicUnipotent
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter M = D.adelicUnipotent hj 0
      (-(algebraMap E (InfiniteAdeleRing E) j • (M.1 - M.1ᴴ)),
        -(algebraMap E 𝔸ᶠ[E] j • (M.2 - M.2ᴴ))) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [adelicCenter_fst, adelicUnipotent_fst,
      shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.fst_zero]
  · rw [adelicCenter_snd, adelicUnipotent_snd,
      shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.snd_zero]

/-- $`z_D(M)` commutes with every adelic unipotent element $`n(c, b)`. -/
theorem commute_adelicCenter_adelicUnipotent
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    Commute (D.adelicCenter M) (D.adelicUnipotent hj c b) := by
  simp only [Commute, SemiconjBy, D.adelicCenter_eq_adelicUnipotent hj,
    adelicUnipotent_mul_adelicUnipotent, Prod.fst_zero, Prod.snd_zero, conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add, add_comm]

/-- $`z_D(M)` is a rational point when $`M` is a matrix over {lean}`E`. -/
theorem adelicCenter_mem_rationalPoints (q : Matrix p p E) :
    D.adelicCenter (q.map (algebraMap E _), q.map (algebraMap E _)) ∈ V.rationalPoints := by
  -- write `z_D` as a unipotent element, with a purely imaginary unit, which every CM field has
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  have h := D.adelicUnipotent_mem_rationalPoints hj 0 (-((j : E) • (q - qᴴ)))
  rw [D.adelicCenter_eq_adelicUnipotent hj]
  convert h using 2
  · simp only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Prod.zero_eq_mk]
  · ext : 1 <;> ext i k <;>
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
        conjTranspose_apply] <;>
      simp

/-- The line shift $`n_u(a)` is, at the infinite places, the line shift along the column
$`x_0^{-1} u` of the archimedean adelic frames. -/
private theorem adelicLineShift_fst (u : Matrix n₀ Unit E)
    (hu : ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) :
        Matrix n₀ Unit (InfiniteAdeleRing E))ᴴ *
      diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _)) =
        (0 : Matrix Unit Unit (InfiniteAdeleRing E)))
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    (D.adelicLineShift hj u a : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.lineShift (Units.star_coe_map_eq_neg algebraMap_star_comm hj) hu
        (Multiplicative.ofAdd a.1) := by
  rw [adelicLineShift_def, adelicUnipotent_fst, lineShift_apply, Prod.fst_zero]

/-- The line shift $`n_u(a)` is, at the finite places, the line shift along the column $`x_0^{-1} u`
of the finite adelic frames. -/
private theorem adelicLineShift_snd (u : Matrix n₀ Unit E)
    (hu : ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) :
        Matrix n₀ Unit 𝔸ᶠ[E])ᴴ * 1 *
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _)) =
        (0 : Matrix Unit Unit 𝔸ᶠ[E]))
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    (D.adelicLineShift hj u a : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.lineShift (Units.star_coe_map_eq_neg algebraMap_star_comm hj) hu
        (Multiplicative.ofAdd a.2) := by
  rw [adelicLineShift_def, adelicUnipotent_snd, lineShift_apply, Prod.snd_zero]

private theorem conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero {u v : Matrix n₀ Unit E}
    (h : uᴴ * V₀.gram * v = 0) :
    ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) :
        Matrix n₀ Unit (InfiniteAdeleRing E))ᴴ *
      diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * v.map (algebraMap E _)) =
        (0 : Matrix Unit Unit (InfiniteAdeleRing E)) := by
  rw [V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_fst, h,
    Matrix.map_zero _ (map_zero _)]

private theorem conjTranspose_inv_frame_snd_mul_eq_zero {u v : Matrix n₀ Unit E}
    (h : uᴴ * V₀.gram * v = 0) :
    ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) : Matrix n₀ Unit 𝔸ᶠ[E])ᴴ *
      (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * v.map (algebraMap E _)) =
        (0 : Matrix Unit Unit 𝔸ᶠ[E]) := by
  rw [V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_snd, h,
    Matrix.map_zero _ (map_zero _)]

variable {u v : Matrix n₀ Unit E}

/-- The line shift along an isotropic column {lean}`u` is additive: $`n_u(a + a') = n_u(a) n_u(a')`.
-/
theorem adelicLineShift_add (hu : uᴴ * V₀.gram * u = 0)
    (a a' : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u (a + a') = D.adelicLineShift hj u a * D.adelicLineShift hj u a' := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [Subgroup.coe_mul, Prod.fst_mul,
      D.adelicLineShift_fst hj u (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu),
      Prod.fst_add, ofAdd_add, map_mul]
  · simp only [Subgroup.coe_mul, Prod.snd_mul,
      D.adelicLineShift_snd hj u (conjTranspose_inv_frame_snd_mul_eq_zero hu),
      Prod.snd_add, ofAdd_add, map_mul]

/-- *Exchange of two line shifts.* For isotropic columns {lean}`u` and {lean}`v` of the core with
$`u^* J_0 v = 1` and adelic rows {lean}`a`, {lean}`b`, $`n_v(b) n_u(a) = z_D(a^* b) n_u(a) n_v(b)`.
-/
theorem adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul (hu : uᴴ * V₀.gram * u = 0)
    (hv : vᴴ * V₀.gram * v = 0) (huv : uᴴ * V₀.gram * v = 1)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj v b * D.adelicLineShift hj u a =
      D.adelicCenter (a.1ᴴ * b.1, a.2ᴴ * b.2) *
        (D.adelicLineShift hj u a * D.adelicLineShift hj v b) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have huv' := V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_fst u v
    rw [huv, Matrix.map_one _ (map_zero _) (map_one _)] at huv'
    have h := D.infiniteSplitting.lineShift_mul_lineShift_eq_shear_mul
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
      (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu)
      (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hv) huv' a.1 b.1
    simp only [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst,
      D.adelicLineShift_fst hj u (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu),
      D.adelicLineShift_fst hj v (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hv),
      conjTranspose_mul, conjTranspose_conjTranspose]
    exact congrArg Subtype.val h
  · have huv' := V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_snd u v
    rw [huv, Matrix.map_one _ (map_zero _) (map_one _)] at huv'
    have h := D.finiteSplitting.lineShift_mul_lineShift_eq_shear_mul
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
      (conjTranspose_inv_frame_snd_mul_eq_zero hu)
      (conjTranspose_inv_frame_snd_mul_eq_zero hv) huv' a.2 b.2
    simp only [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd,
      D.adelicLineShift_snd hj u (conjTranspose_inv_frame_snd_mul_eq_zero hu),
      D.adelicLineShift_snd hj v (conjTranspose_inv_frame_snd_mul_eq_zero hv),
      conjTranspose_mul, conjTranspose_conjTranspose]
    exact congrArg Subtype.val h

end IsotropicSplitting

end TauCeti
