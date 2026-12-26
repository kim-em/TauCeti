/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Pi
public import TauCeti.RingTheory.Perfection.MapEquiv
public import TauCeti.RingTheory.Perfection.Pi
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.Pi

import TauCeti.RingTheory.Ideal.IsPrincipal
import scripts.DocRoles

set_option doc.verso true

/-!
# Tilts and $`A_{\inf}` of products

Let $`(A_i)` be an arbitrary family of commutative rings. Reduction modulo $`p` commutes with the
product, $`(\prod_i A_i) / p \cong \prod_i (A_i / p)`, because the ideal $`p (\prod_i A_i)` consists
of the families of multiples of $`p`. Perfections are computed coordinatewise
({name}`Perfection.piEquiv`), so the projections induce an isomorphism of tilts
$`(\prod_i A_i)^\flat \cong \prod_i A_i^\flat`. Witt vectors are computed coordinatewise as well, so
$`W(\prod_i R_i) \cong \prod_i W(R_i)` for any family of rings, and together these give
$`A_{\inf}(\prod_i A_i) \cong \prod_i A_{\inf}(A_i)`, where $`A_{\inf}(A) = W(A^\flat)`.

When every $`A_i` is $`p`-adically complete, so is the product
({name}`IsAdicComplete.pi_span_natCast`), and the isomorphisms above are compatible with the sharp
maps and with Fontaine's maps $`\theta`: the sharp of a family of compatible root systems is the
family of the sharps, and $`\theta` of the product is the product of the $`\theta`s. So
$`\ker \theta` of the product is the product of the kernels, and it is principal exactly when every
factor's kernel is. This is the input, at the level of tilts and Fontaine's maps, for the stability
of integral perfectoid rings under products and fibre products.

No finiteness is assumed on the index type. The tilt of a ring is formed only when $`p` is not a
unit in it; for the product this holds as soon as the family is nonempty and $`p` is a nonunit in
every factor ({forward}`Pi.fact_not_isUnit_natCast`).

## Main definitions

* {forward}`ModP.piEquiv`:
  $`\operatorname{ModP}(\prod_i A_i, p) \simeq_{+*} \prod_i \operatorname{ModP}(A_i, p)`.
* {forward}`ModP.prodEquiv`:
  $`\operatorname{ModP}(A \times B, p) \simeq_{+*} \operatorname{ModP}(A, p) \times \operatorname{ModP}(B, p)`.
* {forward}`PreTilt.piEquiv`:
  $`\operatorname{PreTilt}(\prod_i A_i, p) \simeq_{+*} \prod_i \operatorname{PreTilt}(A_i, p)`, by
  the projections.
* {forward}`PreTilt.prodEquiv`:
  $`\operatorname{PreTilt}(A \times B, p) \simeq_{+*} \operatorname{PreTilt}(A, p) \times \operatorname{PreTilt}(B, p)`,
  by the projections.
* {forward}`PreTilt.wittVectorPiEquiv`: $`A_{\inf}(\prod_i A_i) \simeq_{+*} \prod_i A_{\inf}(A_i)`.

## Main results

* {forward}`PreTilt.bijective_prod_map`: if $`x \mapsto (f_1 x, f_2 x)` is bijective, then
  $`x \mapsto (\operatorname{map}_p(f_1)(x), \operatorname{map}_p(f_2)(x))` is bijective, where
  $`\operatorname{map}_p` is {name}`PreTilt.map`.

* {forward}`PreTilt.untilt_piEquiv_apply`, {forward}`PreTilt.untilt_piEquiv_symm`: the tilt
  isomorphism is compatible with the sharp maps.
* {forward}`PreTilt.fontaineTheta_wittVectorPiEquiv_apply`,
  {forward}`PreTilt.fontaineTheta_wittVectorPiEquiv_symm`: the $`A_{\inf}` isomorphism is compatible
  with Fontaine's maps.
* {forward}`PreTilt.map_wittVectorPiEquiv_ker_fontaineTheta`: the $`A_{\inf}` isomorphism carries
  $`\ker \theta` of the product onto the product of the kernels.
* {forward}`PreTilt.isPrincipal_ker_fontaineTheta_pi_iff`: $`\ker \theta` of the product is
  principal if and only if $`\ker \theta` of every factor is ({name}`Ideal.isPrincipal_pi_iff`).

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, §2.1.1, p. 10.
-/

public section

open Ideal

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]

namespace ModP

variable (p : ℕ)

/-- Reduction modulo {lean}`p` commutes with products:
$`(\prod_i A_i) / p \simeq_{+*} \prod_i A_i / p`, by the reductions of the projections. -/
noncomputable def piEquiv : ModP (∀ i, A i) p ≃+* ∀ i, ModP (A i) p :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ map p (Pi.evalRingHom A i)) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, pi_dvd_iff]
      intro i
      simpa [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] using congr_fun hx i
    · choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (y i)
      refine ⟨Ideal.Quotient.mk _ a, funext fun i ↦ ?_⟩
      rw [RingHom.pi_apply, map_mk, Pi.evalRingHom_apply, ha]

@[simp]
theorem piEquiv_apply (x : ModP (∀ i, A i) p) (i : ι) :
    piEquiv p x i = map p (Pi.evalRingHom A i) x :=
  (rfl)

@[simp]
theorem piEquiv_mk (a : ∀ i, A i) :
    piEquiv p (Ideal.Quotient.mk _ a) = fun i ↦ Ideal.Quotient.mk _ (a i) :=
  funext fun i ↦ by simp

@[simp]
theorem piEquiv_symm_mk (a : ∀ i, A i) :
    (piEquiv p).symm (fun i ↦ Ideal.Quotient.mk _ (a i)) = Ideal.Quotient.mk _ a :=
  (piEquiv p).symm_apply_eq.mpr (piEquiv_mk p a).symm

/-- Reduction modulo {lean}`p` commutes with binary products:
$`(A \times B) / p \simeq_{+*} (A / p) \times (B / p)`.
-/
noncomputable def prodEquiv {A B : Type*} [CommRing A] [CommRing B] :
    ModP (A × B) p ≃+* ModP A p × ModP B p :=
  RingEquiv.ofBijective ((map p (RingHom.fst A B)).prod (map p (RingHom.snd A B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
      have ha : (p : A) ∣ a := by
        simpa [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] using congrArg Prod.fst hx
      have hb : (p : B) ∣ b := by
        simpa [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] using congrArg Prod.snd hx
      rcases ha with ⟨a', rfl⟩
      rcases hb with ⟨b', rfl⟩
      exact ⟨(a', b'), Prod.ext rfl rfl⟩
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective q.1
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective q.2
      exact ⟨Ideal.Quotient.mk _ (a, b), Prod.ext (by simp [ha]) (by simp [hb])⟩

@[simp]
theorem prodEquiv_apply {A B : Type*} [CommRing A] [CommRing B] (x : ModP (A × B) p) :
    prodEquiv p x = (map p (RingHom.fst A B) x, map p (RingHom.snd A B) x) :=
  (rfl)

theorem prodEquiv_mk {A B : Type*} [CommRing A] [CommRing B] (a : A) (b : B) :
    prodEquiv p (Ideal.Quotient.mk _ (a, b)) = (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b) :=
  Prod.ext (by simp) (by simp)

@[simp]
theorem prodEquiv_symm_mk {A B : Type*} [CommRing A] [CommRing B] (a : A) (b : B) :
    (prodEquiv p).symm (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (a, b) :=
  (prodEquiv p).symm_apply_eq.mpr (prodEquiv_mk p a b).symm

end ModP

/-- A binary product of rings has {lean}`p` a nonunit as soon as {lean}`p` is a nonunit in the first
factor. -/
instance Prod.fact_not_isUnit_natCast (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] : Fact ¬IsUnit (p : A × B) :=
  ⟨fun h ↦ Fact.out (p := ¬IsUnit (p : A)) (h.map (RingHom.fst A B))⟩

/-- A product of rings is a ring in which {lean}`p` is not a unit as soon as the family is nonempty
and {lean}`p` is not a unit in any factor. -/
instance Pi.fact_not_isUnit_natCast (p : ℕ) [Nonempty ι] [∀ i, Fact ¬IsUnit (p : A i)] :
    Fact ¬IsUnit (p : ∀ i, A i) :=
  ⟨fun h ↦ Fact.out (p := ¬IsUnit (p : A (Classical.arbitrary ι))) <|
    (Pi.isUnit_iff.mp h) (Classical.arbitrary ι)⟩

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] [∀ i, Fact ¬IsUnit (p : A i)] [Fact ¬IsUnit (p : ∀ i, A i)]

/-- *The tilt of a product is the product of the tilts*: the projections induce a ring isomorphism
$`(\prod_i A_i)^\flat \simeq_{+*} \prod_i A_i^\flat`, the perfection of {name}`ModP.piEquiv`
({name}`Perfection.mapEquiv`) followed by {name}`Perfection.piEquiv`. -/
noncomputable def piEquiv : PreTilt (∀ i, A i) p ≃+* ∀ i, PreTilt (A i) p :=
  -- `p` is a unit in the zero ring, so the family is nonempty
  haveI : Nonempty ι := not_isEmpty_iff.mp fun _ ↦
    Fact.out (p := ¬IsUnit (p : ∀ i, A i)) (isUnit_of_subsingleton _)
  equivPerfection.trans <| (Perfection.mapEquiv p (ModP.piEquiv p)).trans <|
    (Perfection.piEquiv p).trans <| RingEquiv.piCongrRight fun _ ↦ equivPerfection.symm

variable {p}

@[simp]
theorem piEquiv_apply (x : PreTilt (∀ i, A i) p) (i : ι) :
    piEquiv p x i = map p (Pi.evalRingHom A i) x :=
  ext fun n ↦ by simp [piEquiv]

/-- The coordinates of {lean}`(piEquiv p).symm y` are the families of coordinates of the $`y_i`. -/
@[simp]
theorem coeff_piEquiv_symm (y : ∀ i, PreTilt (A i) p) (n : ℕ) :
    coeff n ((piEquiv p).symm y) = (ModP.piEquiv p).symm fun i ↦ coeff n (y i) := by
  refine ((ModP.piEquiv (A := A) p).symm_apply_eq.mpr (funext fun i ↦ ?_)).symm
  rw [ModP.piEquiv_apply, ← coeff_map, ← piEquiv_apply, RingEquiv.apply_symm_apply]

variable [∀ i, IsAdicComplete (span {(p : A i)}) (A i)]

/-- The sharp of the {lean}`i`-th component of $`x \in (\prod_j A_j)^\flat` is the {lean}`i`-th
component of {lean}`x.untilt`.
-/
theorem untilt_piEquiv_apply (x : PreTilt (∀ i, A i) p) (i : ι) :
    (piEquiv p x i).untilt = x.untilt i := by
  rw [piEquiv_apply, untilt_natural, Pi.evalRingHom_apply]

/-- The sharp of the compatible system corresponding to a family {lean}`y` is the family of sharps.
-/
@[simp]
theorem untilt_piEquiv_symm (y : ∀ i, PreTilt (A i) p) :
    ((piEquiv p).symm y).untilt = fun i ↦ (y i).untilt :=
  funext fun i ↦ by rw [← untilt_piEquiv_apply, RingEquiv.apply_symm_apply]

/-- *The tilt of a binary product is the binary product of the tilts*: the projections induce a ring
isomorphism $`(A \times B)^\flat \simeq_{+*} A^\flat \times B^\flat`, the perfection of
{name}`ModP.prodEquiv` ({name}`Perfection.mapEquiv`) followed by {name}`Perfection.prodEquiv`. -/
noncomputable def prodEquiv (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] :
    PreTilt (A × B) p ≃+* PreTilt A p × PreTilt B p :=
  -- `Nat.lcm.charP` shadows `Prod.charP` (`p.lcm p` is not defeq to `p`), so `Perfection.mapEquiv`
  -- needs `Prod.charP` supplied explicitly here.
  haveI : CharP (ModP A p × ModP B p) p := Prod.charP (ModP A p) (ModP B p) p
  equivPerfection.trans <| (Perfection.mapEquiv p (ModP.prodEquiv p)).trans <|
    (Perfection.prodEquiv p).trans (equivPerfection.symm.prodCongr equivPerfection.symm)

@[simp]
theorem prodEquiv_apply {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] (x : PreTilt (A × B) p) :
    prodEquiv p x = (map p (RingHom.fst A B) x, map p (RingHom.snd A B) x) := by
  have : CharP (ModP A p × ModP B p) p := Prod.charP (ModP A p) (ModP B p) p
  refine Prod.ext ?_ ?_ <;> (ext n; simp [prodEquiv])

/-- The coordinates of {lean}`(prodEquiv p).symm q` are the pairs of coordinates of {lean}`q.1` and
{lean}`q.2`. -/
@[simp]
theorem coeff_prodEquiv_symm {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] (q : PreTilt A p × PreTilt B p) (n : ℕ) :
    coeff n ((prodEquiv p).symm q) = (ModP.prodEquiv p).symm (coeff n q.1, coeff n q.2) := by
  refine ((ModP.prodEquiv p).symm_apply_eq.mpr ?_).symm
  have h1 := congrArg (coeff n) (congrArg Prod.fst ((prodEquiv p).apply_symm_apply q))
  have h2 := congrArg (coeff n) (congrArg Prod.snd ((prodEquiv p).apply_symm_apply q))
  rw [prodEquiv_apply, coeff_map] at h1 h2
  exact Prod.ext h1.symm h2.symm

/-- If two ring homomorphisms {lean}`f₁ : A →+* B₁` and {lean}`f₂ : A →+* B₂` identify {lean}`A`
with $`B_1 \times B_2`, then {lean}`PreTilt.map p f₁` and {lean}`PreTilt.map p f₂` identify
{lean}`PreTilt A p` with {lean}`PreTilt B₁ p × PreTilt B₂ p`. -/
theorem bijective_prod_map {p : ℕ} [Fact p.Prime] {A B₁ B₂ : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B₁)] [Fact ¬IsUnit (p : B₂)]
    (f₁ : A →+* B₁) (f₂ : A →+* B₂) (h : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun x : PreTilt A p ↦ (map p f₁ x, map p f₂ x) := by
  have h' : Function.Bijective (f₁.prod f₂) := h
  let e : A ≃+* B₁ × B₂ := RingEquiv.ofBijective (f₁.prod f₂) h'
  have hcomp : (fun x : PreTilt A p ↦ (map p f₁ x, map p f₂ x)) =
      (prodEquiv p) ∘ mapEquiv p e := funext fun x ↦ by
    simp only [Function.comp_apply, prodEquiv_apply, mapEquiv_apply, ← RingHom.comp_apply,
      ← map_comp]
    exact Prod.ext
      (congrArg (fun g ↦ map p g x) (RingHom.fst_comp_prod f₁ f₂).symm)
      (congrArg (fun g ↦ map p g x) (RingHom.snd_comp_prod f₁ f₂).symm)
  rw [hcomp]
  exact (prodEquiv p).bijective.comp (mapEquiv p e).bijective

end PreTilt

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] [∀ i, Fact ¬IsUnit (p : A i)] [Fact ¬IsUnit (p : ∀ i, A i)]

/-- *$`A_{\inf}` of a product is the product of the $`A_{\inf}`*:
$`W((\prod_i A_i)^\flat) \simeq_{+*} \prod_i W(A_i^\flat)`, the Witt vectors of
{name}`PreTilt.piEquiv` ({name}`WittVector.mapEquiv`) followed by {name}`WittVector.piEquiv`. -/
noncomputable def wittVectorPiEquiv :
    WittVector p (PreTilt (∀ i, A i) p) ≃+* ∀ i, WittVector p (PreTilt (A i) p) :=
  (WittVector.mapEquiv (piEquiv p)).trans (WittVector.piEquiv p)

variable {p}

/-- The {lean}`i`-th component of {lean}`wittVectorPiEquiv p w` is {lean}`w` mapped along the tilt
of the {lean}`i`-th projection. -/
@[simp]
theorem wittVectorPiEquiv_apply (w : WittVector p (PreTilt (∀ i, A i) p)) (i : ι) :
    wittVectorPiEquiv p w i = WittVector.map (map p (Pi.evalRingHom A i)) w :=
  WittVector.ext fun n ↦ by simp [wittVectorPiEquiv, WittVector.map_coeff]

variable [∀ i, IsAdicComplete (span {(p : A i)}) (A i)]

/-- *Fontaine's map of a product*: $`\theta` of the {lean}`i`-th component of
{lean}`wittVectorPiEquiv p w` is the {lean}`i`-th component of $`\theta w`. -/
theorem fontaineTheta_wittVectorPiEquiv_apply (w : WittVector p (PreTilt (∀ i, A i) p)) (i : ι) :
    WittVector.fontaineTheta (A i) p (wittVectorPiEquiv p w i) =
      WittVector.fontaineTheta (∀ i, A i) p w i := by
  rw [wittVectorPiEquiv_apply, WittVector.theta_natural, Pi.evalRingHom_apply]

/-- *Fontaine's map of a product is the product of Fontaine's maps*: under
$`A_{\inf}(\prod_i A_i) \simeq_{+*} \prod_i A_{\inf}(A_i)`, $`\theta` of the product is computed
componentwise. -/
@[simp]
theorem fontaineTheta_wittVectorPiEquiv_symm (v : ∀ i, WittVector p (PreTilt (A i) p)) :
    WittVector.fontaineTheta (∀ i, A i) p ((wittVectorPiEquiv p).symm v) =
      fun i ↦ WittVector.fontaineTheta (A i) p (v i) :=
  funext fun i ↦ by rw [← fontaineTheta_wittVectorPiEquiv_apply, RingEquiv.apply_symm_apply]

/-- *The kernel of Fontaine's map of a product is the product of the kernels*: under
$`A_{\inf}(\prod_i A_i) \simeq_{+*} \prod_i A_{\inf}(A_i)`, $`\ker \theta` corresponds to
$`\prod_i \ker \theta_i`. -/
theorem map_wittVectorPiEquiv_ker_fontaineTheta :
    (RingHom.ker (WittVector.fontaineTheta (∀ i, A i) p)).map (wittVectorPiEquiv (A := A) p :
        WittVector p (PreTilt (∀ i, A i) p) →+* ∀ i, WittVector p (PreTilt (A i) p)) =
      Ideal.pi fun i ↦ RingHom.ker (WittVector.fontaineTheta (A i) p) := by
  ext v
  rw [← comap_symm, mem_comap, RingHom.mem_ker, RingHom.coe_coe,
    fontaineTheta_wittVectorPiEquiv_symm, mem_pi, funext_iff]
  simp [RingHom.mem_ker]

/-- The kernel of Fontaine's map of a product is principal exactly when the kernel of Fontaine's
map of every factor is principal. -/
theorem isPrincipal_ker_fontaineTheta_pi_iff :
    (RingHom.ker (WittVector.fontaineTheta (∀ i, A i) p)).IsPrincipal ↔
      ∀ i, (RingHom.ker (WittVector.fontaineTheta (A i) p)).IsPrincipal := by
  rw [← isPrincipal_pi_iff, ← map_wittVectorPiEquiv_ker_fontaineTheta]
  -- principality is preserved by the ring isomorphism `wittVectorPiEquiv` and by its inverse
  refine ⟨fun h ↦ h.map_ringHom _, fun h ↦ ?_⟩
  have hb : Function.Bijective (wittVectorPiEquiv (A := A) p :
      WittVector p (PreTilt (∀ i, A i) p) →+* ∀ i, WittVector p (PreTilt (A i) p)) :=
    (wittVectorPiEquiv p).bijective
  simpa only [map_symm, comap_map_of_bijective _ hb] using
    h.map_ringHom ((wittVectorPiEquiv (A := A) p).symm :
      (∀ i, WittVector p (PreTilt (A i) p)) →+* WittVector p (PreTilt (∀ i, A i) p))

end PreTilt
