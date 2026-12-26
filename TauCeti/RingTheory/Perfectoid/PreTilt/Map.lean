/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.Teichmuller
public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Span
import TauCeti.RingTheory.AdicCompletion.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the tilt, the sharp map and Fontaine's map

A ring homomorphism $`f` from $`A` to $`B` sends $`pA` into $`pB`, so it induces a ring homomorphism
{forward}`ModP.map` $`p` $`f`, a map $`A / p \to B / p` and, coordinatewise on compatible systems of
$`p`-th roots, a ring homomorphism of tilts {forward}`PreTilt.map` $`p` $`f`, a map
$`A^\flat \to B^\flat`. When $`A` and $`B` are $`p`-adically complete, the sharp map
$`x \mapsto x^\sharp` (Mathlib's {name}`PreTilt.untilt`) and Fontaine's map
$`\theta : W(A^\flat) \to A` (Mathlib's {name}`WittVector.fontaineTheta`) are natural in $`f`:

* $`f(x^\sharp) = (\operatorname{PreTilt.map}(p, f)(x))^\sharp`;
* $`f(\theta_A(w)) = \theta_B(W(\operatorname{PreTilt.map}(p, f))(w))`.

The first identity is the case $`I = (p)` of the naturality of the Teichmüller map
({name}`Perfection.teichmuller₀_map`): $`x^\sharp` is the $`p`-adic limit of the $`p^n`-th powers of
lifts of the coordinates of $`x`, and $`f` preserves these congruences. The second follows from the
first, since a ring homomorphism out of $`W(A^\flat)` into a $`p`-adically separated ring is
determined by its values on Teichmüller representatives
({name}`WittVector.ringHom_ext_teichmuller`), and $`\theta([x]) = x^\sharp`.

These identities let constructions on tilts (products, quotients, base change) be compared with
the corresponding constructions on the rings themselves.

## Main definitions

* {forward}`ModP.map` $`p` $`f`, a ring homomorphism from {name}`ModP` $`A` $`p` to {name}`ModP`
  $`B` $`p`: reduction modulo $`p` of a ring homomorphism.
* {forward}`PreTilt.map` $`p` $`f`, a ring homomorphism from {name}`PreTilt` $`A` $`p` to
  {name}`PreTilt` $`B` $`p`: the induced homomorphism of tilts.
* {forward}`PreTilt.mapEquiv` $`p` $`e`, a ring isomorphism from {name}`PreTilt` $`A` $`p` to
  {name}`PreTilt` $`B` $`p`: the induced isomorphism of tilts, for a ring isomorphism $`e`.
* {forward}`PreTilt.constOfIdempotent` $`p` $`he`, an element of {name}`PreTilt` $`R` $`p`: the
  constant-sequence lift of an idempotent $`e : R` to the tilt.
* {forward}`PreTilt.mapAlgHom` $`hS` $`hS'` $`h`: for an $`R`-algebra homomorphism $`h : S \to S'`,
  its tilt $`h^\flat` as an $`R^\flat`-algebra homomorphism $`S^\flat \to {S'}^\flat`.
* {forward}`WittVector.mapTiltAlgHom` $`hS` $`hS'` $`h`: for an $`R`-algebra homomorphism
  $`h : S \to S'`, the Witt vectors $`W(h^\flat)` of its tilt as a $`W(R^\flat)`-algebra
  homomorphism $`W(S^\flat) \to W({S'}^\flat)`.
* {forward}`WittVector.fontaineThetaAlgHom` $`hR` $`hS`: for $`p`-adically complete $`R` and an
  $`R`-algebra $`S`, Fontaine's map $`\theta_S` as a $`W(R^\flat)`-algebra homomorphism
  $`W(S^\flat) \to S`.

## Main results

* {forward}`PreTilt.coeff_map`: the coordinates of {forward}`PreTilt.map` $`p` $`f` $`x` are the
  reductions of those of $`x`.
* {forward}`PreTilt.map_id`, {forward}`PreTilt.map_comp`: functoriality.
* {forward}`PreTilt.untilt_natural`: naturality of the sharp map,
  $`(\operatorname{PreTilt.map}(p, f)(x))^\sharp = f(x^\sharp)`.
* {forward}`PreTilt.apply_untilt_eq_of_map_eq`: for $`f`, a ring homomorphism from $`A` to $`C`, and
  $`g`, a ring homomorphism from $`B` to $`C`, with $`C` only $`p`-adically Hausdorff, elements of
  $`A^\flat` and $`B^\flat` with the same image in $`C^\flat` have sharps with the same image in
  $`C`.
* {forward}`WittVector.theta_natural`: naturality of Fontaine's map.
* {forward}`WittVector.map_mapEquiv_ker_fontaineTheta`: a ring isomorphism $`e : A \simeq_{+*} B`
  induces an isomorphism $`W(A^\flat) \simeq_{+*} W(B^\flat)` carrying $`\ker \theta_A` onto
  $`\ker \theta_B`.
* {forward}`PreTilt.map_eq_map_iff`: if $`\theta_A` is surjective, ring homomorphisms $`A \to B`
  with the same tilt are equal.
* {forward}`PreTilt.map_constOfIdempotent`, {forward}`PreTilt.map_constOfIdempotent_eq_zero_iff`:
  functoriality and kernel characterization for constant idempotent lifts.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.2.
* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, §2.1.1.
-/

public section

open Ideal

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

namespace ModP

variable (p : ℕ)

/-- The reduction modulo {lean}`p` of a ring homomorphism {lean}`f : A →+* B`, as a ring
homomorphism $`A / p \to B / p`; it is well defined because {lean}`f` maps $`pA` into $`pB`. -/
noncomputable def map (f : A →+* B) : ModP A p →+* ModP B p :=
  quotientMap _ f <| span_le.mpr <| Set.singleton_subset_iff.mpr <| by
    rw [SetLike.mem_coe, mem_comap, map_natCast]
    exact mem_span_singleton_self _

@[simp]
theorem map_mk (f : A →+* B) (a : A) :
    map p f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) :=
  quotientMap_mk ..

@[simp]
theorem map_id : map p (RingHom.id A) = RingHom.id (ModP A p) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp

theorem map_comp (g : B →+* C) (f : A →+* B) : map p (g.comp f) = (map p g).comp (map p f) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp

end ModP

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
  [Fact ¬IsUnit (p : C)]

/-- The ring homomorphism of tilts $`A^\flat \to B^\flat` induced by a ring homomorphism
{lean}`f : A →+* B`: it reduces every coordinate of a compatible system of {lean}`p`-th roots in
$`A / p` along {lean}`f`.
-/
noncomputable def map (f : A →+* B) : PreTilt A p →+* PreTilt B p :=
  Perfection.map p (ModP.map p f)

variable {p}

@[simp]
theorem coeff_map (f : A →+* B) (x : PreTilt A p) (n : ℕ) :
    coeff n (map p f x) = ModP.map p f (coeff n x) := by
  rw [coeff_def, coeff_def]
  -- `PreTilt A p` is by definition `Perfection (ModP A p) p`, and `map p f` is `Perfection.map`
  exact Perfection.coeff_map p (ModP.map p f) x n

variable (p) in
@[simp]
theorem map_id : map p (RingHom.id A) = RingHom.id (PreTilt A p) :=
  RingHom.ext fun x ↦ ext fun n ↦ by simp

variable (p) in
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map p (g.comp f) = (map p g).comp (map p f) :=
  RingHom.ext fun x ↦ ext fun n ↦ by simp [ModP.map_comp]

variable (p) in
/-- The ring isomorphism of tilts $`A^\flat \simeq_{+*} B^\flat` induced by a ring isomorphism
{lean}`e : A ≃+* B`: it is {lean}`PreTilt.map p (e : A →+* B)`, with inverse
{lean}`PreTilt.map p (e.symm : B →+* A)`. -/
noncomputable def mapEquiv (e : A ≃+* B) : PreTilt A p ≃+* PreTilt B p :=
  .ofRingHom (map p e) (map p e.symm)
    (by rw [← map_comp, RingEquiv.comp_symm, map_id])
    (by rw [← map_comp, RingEquiv.symm_comp, map_id])

@[simp]
theorem coe_mapEquiv (e : A ≃+* B) :
    (mapEquiv p e : PreTilt A p →+* PreTilt B p) = map p e :=
  (rfl)

@[simp]
theorem mapEquiv_apply (e : A ≃+* B) (x : PreTilt A p) : mapEquiv p e x = map p e x :=
  (rfl)

@[simp]
theorem mapEquiv_symm (e : A ≃+* B) : (mapEquiv p e).symm = mapEquiv p e.symm :=
  (rfl)

/-- *Naturality of the sharp map*: for {lean}`p`-adically complete {lean}`A` and {lean}`B`, a ring
homomorphism {lean}`f : A →+* B` satisfies
{lean}`(PreTilt.map p f x).untilt = f x.untilt`. -/
@[simp]
theorem untilt_natural [IsAdicComplete (span {(p : A)}) A] [IsAdicComplete (span {(p : B)}) B]
    (f : A →+* B) (x : PreTilt A p) : (map p f x).untilt = f x.untilt := by
  rw [← teichmuller₀_equivPerfection, ← teichmuller₀_equivPerfection]
  refine Eq.trans ?_ (Perfection.teichmuller₀_map (J := span {(p : B)}) f ?_ (equivPerfection x))
  · -- `PreTilt.map p f` is `Perfection.map` of `ModP.map p f`, an `Ideal.quotientMap`
    congr 1
    ext n
    simp [ModP.map]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Let {lean}`f : A →+* C` and {lean}`g : B →+* C` be ring homomorphisms out of {lean}`p`-adically
complete rings into a {lean}`p`-adically Hausdorff ring {lean}`C`, which need not be complete. If
$`u \in A^\flat` and $`v \in B^\flat` have the same image in $`C^\flat`, then
$`f(u^\sharp) = g(v^\sharp)`. -/
theorem apply_untilt_eq_of_map_eq [IsAdicComplete (span {(p : A)}) A]
    [IsAdicComplete (span {(p : B)}) B] [IsHausdorff (span {(p : C)}) C] {f : A →+* C}
    {g : B →+* C} {u : PreTilt A p} {v : PreTilt B p} (h : map p f u = map p g v) :
    f u.untilt = g v.untilt := by
  refine (IsHausdorff.eq_iff_smodEq (I := span {(p : C)})).mpr fun k ↦ ?_
  rw [TauCeti.sModEq_span_singleton_pow_iff]
  -- `u♯` and `v♯` are the `p ^ k`-th powers of the sharps of the `p ^ k`-th roots of `u` and `v`,
  -- whose images under `f` and `g` agree modulo `p`
  have hdvd : (p : C) ∣ f (untilt ((frobeniusEquiv (PreTilt A p) p).symm^[k] u)) -
      g (untilt ((frobeniusEquiv (PreTilt B p) p).symm^[k] v)) := by
    have hk := congr(coeff k $h)
    rwa [coeff_map, coeff_map, coeff_eq_mk_untilt_iterate, coeff_eq_mk_untilt_iterate,
      ModP.map_mk, ModP.map_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hk
  rw [← untilt_iterate_frobeniusEquiv_symm_pow u k, ← untilt_iterate_frobeniusEquiv_symm_pow v k,
    map_pow, map_pow]
  exact (pow_dvd_pow _ k.le_succ).trans (dvd_sub_pow_of_dvd_sub hdvd k)

end PreTilt

namespace WittVector

variable {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (span {(p : A)}) A] [IsAdicComplete (span {(p : B)}) B]

/-- *Naturality of Fontaine's map*: for {lean}`p`-adically complete {lean}`A` and {lean}`B` and a
ring homomorphism {lean}`f : A →+* B`,
{lean}`(fontaineTheta B p).comp (WittVector.map (PreTilt.map p f)) = f.comp (fontaineTheta A p)`.
-/
theorem theta_natural_comp (f : A →+* B) :
    (fontaineTheta B p).comp (map (PreTilt.map p f)) = f.comp (fontaineTheta A p) :=
  ringHom_ext_teichmuller fun x ↦ by
    simp [map_teichmuller, fontaineTheta_teichmuller]

/-- *Naturality of Fontaine's map*, elementwise:
{lean}`fontaineTheta B p (WittVector.map (PreTilt.map p f) w) = f (fontaineTheta A p w)`. -/
@[simp]
theorem theta_natural (f : A →+* B) (w : WittVector p (PreTilt A p)) :
    fontaineTheta B p (map (PreTilt.map p f) w) = f (fontaineTheta A p w) :=
  congr($(theta_natural_comp f) w)

/-- *A ring isomorphism carries the kernel of Fontaine's map onto the kernel of Fontaine's map.* For
{lean}`p`-adically complete {lean}`A` and {lean}`B` and {lean}`e : A ≃+* B`, the isomorphism
$`W(A^\flat) \simeq_{+*} W(B^\flat)` induced by {lean}`e` carries $`\ker \theta_A` onto
$`\ker \theta_B`, by naturality of $`\theta`. -/
theorem map_mapEquiv_ker_fontaineTheta (e : A ≃+* B) :
    (RingHom.ker (fontaineTheta A p)).map
      (mapEquiv (p := p) (PreTilt.mapEquiv p e) : WittVector p (PreTilt A p) →+* _) =
      RingHom.ker (fontaineTheta B p) := by
  ext w
  rw [← Ideal.comap_symm]
  simp [RingHom.mem_ker]

end WittVector

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (span {(p : A)}) A] [IsAdicComplete (span {(p : B)}) B]

/-- *Tilting is faithful on rings with surjective Fontaine map.* If $`\theta_A` is surjective, for
instance if {lean}`A` is integral perfectoid, two ring homomorphisms $`A \to B` with the same tilt
are equal. -/
theorem map_eq_map_iff (hθ : Function.Surjective (WittVector.fontaineTheta A p))
    {h₁ h₂ : A →+* B} : map p h₁ = map p h₂ ↔ h₁ = h₂ := by
  refine ⟨fun h ↦ (RingHom.cancel_right hθ).mp ?_, fun h ↦ h ▸ rfl⟩
  rw [← WittVector.theta_natural_comp, ← WittVector.theta_natural_comp, h]

end PreTilt

/-! ### Over a base

Let $`R \to S` and $`R \to S'` be ring homomorphisms. Regarding $`S^\flat` and $`{S'}^\flat` as
$`R^\flat`-algebras through the tilts of the structure maps, the tilt of an $`R`-algebra
homomorphism $`h : S \to S'` is an $`R^\flat`-algebra homomorphism
$`h^\flat : S^\flat \to {S'}^\flat`. Similarly, regard $`W(S^\flat)` and $`W({S'}^\flat)` as
$`W(R^\flat)`-algebras through the Witt vectors of the tilts of the structure maps. Then the Witt
vectors of the tilt of an $`R`-algebra homomorphism $`h : S \to S'` form a $`W(R^\flat)`-algebra
homomorphism $`W(h^\flat) : W(S^\flat) \to W({S'}^\flat)`. If moreover $`R` and $`S` are
$`p`-adically complete, $`R` is regarded as a $`W(R^\flat)`-algebra through $`\theta_R`, and $`S`
through $`R`, then naturality of Fontaine's map makes $`\theta_S` a $`W(R^\flat)`-algebra
homomorphism. -/

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {R S S' S'' : Type*} [CommRing R] [CommRing S] [CommRing S']
  [CommRing S''] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : S')]
  [Fact ¬IsUnit (p : S'')] [Algebra R S] [Algebra R S'] [Algebra R S'']
  [Algebra (PreTilt R p) (PreTilt S p)] [Algebra (PreTilt R p) (PreTilt S' p)]
  [Algebra (PreTilt R p) (PreTilt S'' p)]

/-- The tilt $`h^\flat : S^\flat \to {S'}^\flat` of an {lean}`R`-algebra homomorphism
$`h : S \to S'`, as an $`R^\flat`-algebra homomorphism, where $`S^\flat` and $`{S'}^\flat` are
$`R^\flat`-algebras through the tilts of the structure maps. -/
noncomputable def mapAlgHom
    (hS : algebraMap (PreTilt R p) (PreTilt S p) = PreTilt.map p (algebraMap R S))
    (hS' : algebraMap (PreTilt R p) (PreTilt S' p) = PreTilt.map p (algebraMap R S'))
    (h : S →ₐ[R] S') :
    PreTilt S p →ₐ[PreTilt R p] PreTilt S' p where
  __ := PreTilt.map p (h : S →+* S')
  commutes' x := by
    -- Rewrite the `toFun` field inherited from the ring map as its coercion.
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_ofClass]
    -- `h♭ ∘ (R → S)♭ = (h ∘ (R → S))♭ = (R → S')♭`.
    rw [hS, hS', ← RingHom.comp_apply, ← PreTilt.map_comp, AlgHom.comp_algebraMap]

/-- The underlying ring homomorphism of {lean}`mapAlgHom hS hS' h` is $`h^\flat`. -/
@[simp]
theorem coe_mapAlgHom
    (hS : algebraMap (PreTilt R p) (PreTilt S p) = PreTilt.map p (algebraMap R S))
    (hS' : algebraMap (PreTilt R p) (PreTilt S' p) = PreTilt.map p (algebraMap R S'))
    (h : S →ₐ[R] S') :
    (mapAlgHom hS hS' h : PreTilt S p →+* PreTilt S' p) = PreTilt.map p (h : S →+* S') :=
  (rfl)

/-- {lean}`mapAlgHom hS hS' h` sends {lean}`x` to $`h^\flat(x)`. -/
@[simp]
theorem mapAlgHom_apply
    (hS : algebraMap (PreTilt R p) (PreTilt S p) = PreTilt.map p (algebraMap R S))
    (hS' : algebraMap (PreTilt R p) (PreTilt S' p) = PreTilt.map p (algebraMap R S'))
    (h : S →ₐ[R] S') (x : PreTilt S p) :
    mapAlgHom hS hS' h x = PreTilt.map p (h : S →+* S') x :=
  (rfl)

/-- The tilt of the identity is the identity. -/
@[simp]
theorem mapAlgHom_id
    (hS : algebraMap (PreTilt R p) (PreTilt S p) = PreTilt.map p (algebraMap R S)) :
    mapAlgHom hS hS (AlgHom.id R S) = AlgHom.id (PreTilt R p) (PreTilt S p) :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun (PreTilt.map_id p (A := S)) x

/-- The tilt of a composite is the composite of the tilts. -/
@[simp]
theorem mapAlgHom_comp
    (hS : algebraMap (PreTilt R p) (PreTilt S p) = PreTilt.map p (algebraMap R S))
    (hS' : algebraMap (PreTilt R p) (PreTilt S' p) = PreTilt.map p (algebraMap R S'))
    (hS'' : algebraMap (PreTilt R p) (PreTilt S'' p) = PreTilt.map p (algebraMap R S''))
    (g : S' →ₐ[R] S'') (f : S →ₐ[R] S') :
    mapAlgHom hS hS'' (g.comp f) = (mapAlgHom hS' hS'' g).comp (mapAlgHom hS hS' f) :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun (PreTilt.map_comp p (g : S' →+* S'') (f : S →+* S')) x

end PreTilt

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S']
  [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : S')] [Algebra R S]
  [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p))]

/-- The Witt vectors $`W(h^\flat) : W(S^\flat) \to W({S'}^\flat)` of the tilt of an
{lean}`R`-algebra homomorphism $`h : S \to S'`, as a $`W(R^\flat)`-algebra homomorphism, where
$`W(S^\flat)` and $`W({S'}^\flat)` are $`W(R^\flat)`-algebras through the Witt vectors of the tilts
of the structure maps. -/
noncomputable def mapTiltAlgHom [Algebra R S']
    [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p))]
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (hS' : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p)) =
      WittVector.map (PreTilt.map p (algebraMap R S')))
    (h : S →ₐ[R] S') :
    WittVector p (PreTilt S p) →ₐ[WittVector p (PreTilt R p)] WittVector p (PreTilt S' p) where
  __ := WittVector.map (PreTilt.map p (h : S →+* S'))
  commutes' w := by
    -- Rewrite the `toFun` field inherited from the ring map as its coercion.
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_ofClass]
    -- `W(h♭) ∘ W((R → S)♭) = W((h ∘ (R → S))♭) = W((R → S')♭)`.
    rw [hS, hS', ← RingHom.comp_apply, ← _root_.WittVector.map_comp, ← PreTilt.map_comp,
      AlgHom.comp_algebraMap]

/-- The underlying ring homomorphism of {lean}`mapTiltAlgHom hS hS' h` is $`W(h^\flat)`. -/
@[simp]
theorem coe_mapTiltAlgHom [Algebra R S']
    [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p))]
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (hS' : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p)) =
      WittVector.map (PreTilt.map p (algebraMap R S')))
    (h : S →ₐ[R] S') :
    (mapTiltAlgHom hS hS' h : WittVector p (PreTilt S p) →+* WittVector p (PreTilt S' p)) =
      WittVector.map (PreTilt.map p (h : S →+* S')) :=
  (rfl)

/-- {lean}`mapTiltAlgHom hS hS' h` sends {lean}`w` to $`W(h^\flat)(w)`. -/
@[simp]
theorem mapTiltAlgHom_apply [Algebra R S']
    [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p))]
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (hS' : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p)) =
      WittVector.map (PreTilt.map p (algebraMap R S')))
    (h : S →ₐ[R] S') (w : WittVector p (PreTilt S p)) :
    mapTiltAlgHom hS hS' h w = WittVector.map (PreTilt.map p (h : S →+* S')) w :=
  (rfl)

variable [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S]
  [Algebra (WittVector p (PreTilt R p)) R] [Algebra (WittVector p (PreTilt R p)) S]
  [IsScalarTower (WittVector p (PreTilt R p)) R S]

/-- Fontaine's map $`\theta_S : W(S^\flat) \to S` as a $`W(R^\flat)`-algebra homomorphism, where
{lean}`R` is a $`W(R^\flat)`-algebra through $`\theta_R`, {lean}`S` through {lean}`R`, and
$`W(S^\flat)` through the Witt vectors of the tilt of the structure map $`R \to S`. -/
noncomputable def fontaineThetaAlgHom
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S))) :
    WittVector p (PreTilt S p) →ₐ[WittVector p (PreTilt R p)] S where
  __ := fontaineTheta S p
  commutes' w := by
    -- Rewrite the `toFun` field inherited from the ring map as its coercion.
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_ofClass]
    rw [hS, theta_natural, IsScalarTower.algebraMap_apply (WittVector p (PreTilt R p)) R S w, hR]

/-- The underlying ring homomorphism of {lean}`fontaineThetaAlgHom hR hS` is $`\theta_S`. -/
@[simp]
theorem coe_fontaineThetaAlgHom
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S))) :
    (fontaineThetaAlgHom hR hS : WittVector p (PreTilt S p) →+* S) = fontaineTheta S p :=
  (rfl)

/-- {lean}`fontaineThetaAlgHom hR hS` sends {lean}`w` to $`\theta_S w`. -/
@[simp]
theorem fontaineThetaAlgHom_apply
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (w : WittVector p (PreTilt S p)) :
    fontaineThetaAlgHom hR hS w = fontaineTheta S p w :=
  (rfl)

end WittVector

namespace PreTilt

section Idempotent

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [Fact ¬IsUnit (p : R)]

/-- The constant sequence $`(e \bmod p, e \bmod p, \ldots)` in {lean}`PreTilt R p` for an idempotent
$`e : R`.
-/
noncomputable def constOfIdempotent {e : R} (he : IsIdempotentElem e) : PreTilt R p :=
  ⟨fun _ ↦ Ideal.Quotient.mk _ e, fun _ ↦ by rw [← map_pow, he.pow_eq hp.out.ne_zero]⟩

@[simp]
theorem coeff_constOfIdempotent {e : R} (he : IsIdempotentElem e) (n : ℕ) :
    PreTilt.coeff n (constOfIdempotent p he) = Ideal.Quotient.mk _ e := by
  rw [PreTilt.coeff_def]; rfl

@[simp]
theorem constOfIdempotent_zero :
    constOfIdempotent p (IsIdempotentElem.zero (M₀ := R)) = 0 :=
  PreTilt.ext fun n ↦ by simp

@[simp]
theorem constOfIdempotent_one :
    constOfIdempotent p (IsIdempotentElem.one (M := R)) = 1 :=
  PreTilt.ext fun n ↦ by simp

@[simp]
theorem constOfIdempotent_mul {e₁ e₂ : R} (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) :
    constOfIdempotent p (h₁.mul_of_commute (Commute.all e₁ e₂) h₂) =
      constOfIdempotent p h₁ * constOfIdempotent p h₂ :=
  PreTilt.ext fun n ↦ by simp

/-- {lean}`constOfIdempotent p he` is an idempotent of {lean}`PreTilt R p`. -/
theorem isIdempotentElem_constOfIdempotent {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (constOfIdempotent p he) :=
  PreTilt.ext fun n ↦ by rw [map_mul, coeff_constOfIdempotent, ← map_mul, he.eq]

section Map

variable {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]

@[simp]
theorem map_constOfIdempotent (f : R →+* S) {e : R} (he : IsIdempotentElem e) :
    PreTilt.map p f (constOfIdempotent p he) = constOfIdempotent p (he.map f) :=
  PreTilt.ext fun n ↦ by
    rw [coeff_map, coeff_constOfIdempotent, coeff_constOfIdempotent, ModP.map_mk]

/-- The tilt of {lean}`f : R →+* S` annihilates {lean}`constOfIdempotent p he` iff $`f e \in (p)`.
-/
theorem map_constOfIdempotent_eq_zero_iff (f : R →+* S) {e : R} (he : IsIdempotentElem e) :
    PreTilt.map p f (constOfIdempotent p he) = 0 ↔ f e ∈ Ideal.span {(p : S)} := by
  refine ⟨fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_, fun h ↦ PreTilt.ext fun n ↦ ?_⟩
  · simpa [coeff_map, coeff_constOfIdempotent, ModP.map_mk] using congrArg (PreTilt.coeff 0) h
  · rw [coeff_map, coeff_constOfIdempotent, ModP.map_mk, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h

end Map

end Idempotent

end PreTilt
