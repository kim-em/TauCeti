/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PrelogPushout
public import TauCeti.RingTheory.DeltaRing.Log.Groupification
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a $`\delta_{\log}`-ring along $`M \subseteq N \subseteq M^{gp}`

Let $`(A, \alpha : M \to A, \delta_{\log})` (with $`\alpha` a monoid homomorphism) be a
$`\delta_{\log}`-ring with $`p` in the Jacobson radical of $`A`, and let $`N` be a submonoid of the
group completion $`M^{gp}` containing the image of $`M`. Then the ring
$`A' = A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` ({name}`TauCeti.PrelogPushout`), with its prelog
structure $`N \to A'`, carries a unique $`\delta`-structure for which $`A \to A'` is a $`\delta`-map
and $`(A', N)`, with the extension of $`\delta_{\log}` to $`M^{gp}`
({name}`TauCeti.DeltaLogStructure.deltaLogGp`), is a $`\delta_{\log}`-ring. A morphism of
$`\delta_{\log}`-rings $`(A, M) \to (B, L)` factors, for each extension a monoid homomorphism
$`g : N \to L` of its monoid map, uniquely through $`(A, M) \to (A', N)` by a morphism with monoid
map $`g` (Koshikawa, Proposition 2.16). This is the construction behind the exactification of
$`\delta_{\log}`-triples, where $`N = (h^{gp})^{-1}(N')` for a surjection $`h : M \to N'`.

The $`\delta`-structure is constructed as a section of the zeroth coordinate of the length-two Witt
vectors $`W_2(A')` ({name}`TauCeti.DeltaRing.equivWittSection`), with no $`p`-torsion-freeness
hypothesis: the section is $`A' \to W_2(A')`, induced by the Witt section $`x \mapsto (x, \delta x)`
of $`A` and by $`n \mapsto [n] \cdot (1, \delta_{\log}(n))` on $`N`, where $`[n]` is the Teichmüller
representative. These agree on $`M` because
$`(\alpha(m), \delta(\alpha(m))) = [\alpha(m)] \cdot (1, \delta_{\log}(m))`. No integrality of $`M`
is needed.

## Main definitions

* {forward}`TauCeti.DeltaLogStructure.extensionDeltaRing`: the $`\delta`-structure on
  $`A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]`.
* {forward}`TauCeti.DeltaLogStructure.extension`: the $`\delta_{\log}`-structure on
  $`N \to A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]`.
* {forward}`TauCeti.DeltaLogStructure.toExtension`: the morphism
  $`(A, M) \to (A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)`.
* {forward}`TauCeti.DeltaLogStructure.extensionLift`: the factorization of a morphism of
  $`\delta_{\log}`-rings out of $`(A, M)` through $`(A', N)` with a given monoid map a monoid
  homomorphism $`g : N \to L` extending its own.

## Main statements

* {forward}`TauCeti.DeltaLogStructure.isDeltaMap_algebraMap_extensionDeltaRing`: $`A \to A'` is a
  $`\delta`-map.
* {forward}`TauCeti.DeltaLogStructure.eq_extensionDeltaRing`: uniqueness of the $`\delta`-structure.
* {forward}`TauCeti.DeltaLogStructure.extensionLift_comp_toExtension` and
  {forward}`TauCeti.DeltaLogStructure.eq_extensionLift`: the universal property of $`(A', N)`.

## References

* T. Koshikawa, _Logarithmic prismatic cohomology I_, §2, Proposition 2.16.
-/

public section

namespace TauCeti

namespace DeltaLogStructure

open DeltaRing TruncatedWittVector Algebra

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A] [CommMonoid M]
  {α : M →* A} (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A)
  {N : Submonoid (GrothendieckGroup M)} (hN : ∀ m, GrothendieckGroup.of m ∈ N)

section WittSection

/-- The monoid homomorphism $`N \to_{*} W_2(A')`, $`n \mapsto [n] \cdot (1, \delta_{\log}(n))`,
where $`A'` is the pushout $`A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]`. -/
private noncomputable def extensionWittLog :
    N →* TruncatedWittVector p 2 (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  (teichmuller p 2).comp (PrelogPushout.of α _) *
    ((TruncatedWittVector.map (p := p) 2 (algebraMap A _)).toMonoidHom.comp
      ((Units.coeHom _).comp ((D.wittLogGp hp).comp N.subtype)))

private theorem extensionWittLog_apply (n : N) :
    extensionWittLog D hp hN n =
      teichmuller p 2 (PrelogPushout.of α _ n) *
        TruncatedWittVector.map 2 (algebraMap A _) (D.wittLogGp hp n) :=
  (rfl)

/-- The Witt section of the extended $`\delta`-structure, $`A' \to W_2(A')`. -/
private noncomputable def extensionWittSection :
    PrelogPushout α (GrothendieckGroup.of.codRestrict N hN) →+*
      TruncatedWittVector p 2 (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  PrelogPushout.lift ((TruncatedWittVector.map 2 (algebraMap A _)).comp (wittSection p A))
    (extensionWittLog D hp hN) fun m => by
      rw [extensionWittLog_apply, PrelogPushout.of_comp_apply, MonoidHom.codRestrict_apply,
        coe_wittLogGp_of]
      simp [D.wittSection_eq_teichmuller_mul_wittLog]

private theorem extensionWittSection_algebraMap (a : A) :
    extensionWittSection D hp hN (algebraMap A _ a) =
      TruncatedWittVector.map 2 (algebraMap A _) (wittSection p A a) :=
  PrelogPushout.lift_algebraMap _ _ _ a

private theorem extensionWittSection_of (n : N) :
    extensionWittSection D hp hN (PrelogPushout.of α _ n) = extensionWittLog D hp hN n :=
  PrelogPushout.lift_of _ _ _ n

private theorem constantCoeff_comp_extensionWittSection :
    constantCoeff.comp (extensionWittSection D hp hN) = RingHom.id _ := by
  refine PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)
  · simp [extensionWittSection_algebraMap, constantCoeff_apply]
  · simp [extensionWittSection_of, extensionWittLog_apply, constantCoeff_apply]

end WittSection

/-- The $`\delta`-structure on $`A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]`, for a
$`\delta_{\log}`-ring $`(A, M)` with {lean}`p` in the Jacobson radical of {lean}`A` and a submonoid
{lean}`N` of $`M^{gp}` containing the image of {lean}`M` (Koshikawa, Proposition 2.16). It is the
only $`\delta`-structure for which $`A \to A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` is a
$`\delta`-map and $`\delta(1 \otimes n) = (1 \otimes n)^p \cdot \delta_{\log}(n)` for the extension
{name}`deltaLogGp` of $`\delta_{\log}` ({forward}`eq_extensionDeltaRing`). -/
@[instance_reducible]
noncomputable def extensionDeltaRing :
    DeltaRing p (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  ofWittSection (extensionWittSection D hp hN) (constantCoeff_comp_extensionWittSection D hp hN)

private theorem wittSection_extensionDeltaRing :
    @wittSection p _ _ _ (D.extensionDeltaRing hp hN) = extensionWittSection D hp hN :=
  wittSection_ofWittSection _ _

/-- The structure map $`A \to A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` is a $`\delta`-map for the
extended $`\delta`-structure.
-/
theorem isDeltaMap_algebraMap_extensionDeltaRing :
    letI := D.extensionDeltaRing hp hN
    IsDeltaMap p (algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN))) := by
  let := D.extensionDeltaRing hp hN
  rw [isDeltaMap_iff_wittSection_comp, wittSection_extensionDeltaRing]
  exact RingHom.ext (extensionWittSection_algebraMap D hp hN)

/-- The extended $`\delta`-structure extends the $`\delta`-structure of {lean}`A`. -/
@[simp]
theorem delta_extensionDeltaRing_algebraMap (a : A) :
    (D.extensionDeltaRing hp hN).delta (algebraMap A _ a) = algebraMap A _ (delta p a) := by
  let := D.extensionDeltaRing hp hN
  exact ((D.isDeltaMap_algebraMap_extensionDeltaRing hp hN).map_delta a).symm

/-- The value of the extended $`\delta`-structure on the prelog structure:
$`\delta(1 \otimes n) = (1 \otimes n)^p \cdot \delta_{\log}(n)`. -/
@[simp]
theorem delta_extensionDeltaRing_of (n : N) :
    (D.extensionDeltaRing hp hN).delta (PrelogPushout.of α _ n) =
      PrelogPushout.of α _ n ^ p * algebraMap A _ (D.deltaLogGp hp n) := by
  rw [extensionDeltaRing, delta_ofWittSection, extensionWittSection_of, extensionWittLog_apply,
    teichmuller_mul_coeff, map_coeff, wittLogGp_coeff_one]
  simp

/-- Uniqueness of the extended $`\delta`-structure: a $`\delta`-structure on
$`A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` for which
$`A \to A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` is a $`\delta`-map and
$`\delta(1 \otimes n) = (1 \otimes n)^p \cdot \delta_{\log}(n)` for every $`n \in N` is
{name}`extensionDeltaRing` (Koshikawa, Proposition 2.16). -/
theorem eq_extensionDeltaRing
    (d : DeltaRing p (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)))
    (hd : IsDeltaMap p (algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN))))
    (hdN : ∀ n : N, PrelogPushout.of α _ n ^ p * algebraMap A _ (D.deltaLogGp hp n) =
      d.delta (PrelogPushout.of α _ n)) :
    d = D.extensionDeltaRing hp hN := by
  apply (equivWittSection p _).injective
  refine Subtype.ext ?_
  rw [equivWittSection_apply, equivWittSection_apply, wittSection_extensionDeltaRing]
  refine PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)
  · rw [extensionWittSection_algebraMap]
    exact congr($((isDeltaMap_iff_wittSection_comp _).mp hd) a)
  · rw [extensionWittSection_of, extensionWittLog_apply]
    ext i
    fin_cases i
    · simp
    · simp [hdN]

/-- There is exactly one $`\delta`-structure on $`A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` for which
$`A \to A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` is a $`\delta`-map and
$`\delta(1 \otimes n) = (1 \otimes n)^p \cdot \delta_{\log}(n)` for every $`n \in N`, with
$`\delta_{\log}` extended to $`M^{gp}` (Koshikawa, Proposition 2.16). -/
theorem existsUnique_deltaRing_extension :
    ∃! d : DeltaRing p (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)),
      IsDeltaMap p (algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN))) ∧
        ∀ n : N, PrelogPushout.of α _ n ^ p * algebraMap A _ (D.deltaLogGp hp n) =
          d.delta (PrelogPushout.of α _ n) :=
  ⟨D.extensionDeltaRing hp hN,
    ⟨D.isDeltaMap_algebraMap_extensionDeltaRing hp hN,
      fun n => (D.delta_extensionDeltaRing_of hp hN n).symm⟩,
    fun d hd => D.eq_extensionDeltaRing hp hN d hd.1 hd.2⟩

/-- The $`\delta_{\log}`-structure on the prelog structure
$`N \to A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]`, for the extended $`\delta`-structure, with
$`\delta_{\log}(1 \otimes n)` the image of the extension {name}`deltaLogGp` of $`\delta_{\log}` to
$`M^{gp}` (Koshikawa, Proposition 2.16). -/
noncomputable def extension :
    letI := D.extensionDeltaRing hp hN
    DeltaLogStructure p (PrelogPushout.of α (GrothendieckGroup.of.codRestrict N hN)) :=
  letI := D.extensionDeltaRing hp hN
  { deltaLog n := algebraMap A _ (D.deltaLogGp hp n)
    deltaLog_one := by simp
    pow_mul_deltaLog n := (D.delta_extensionDeltaRing_of hp hN n).symm
    deltaLog_mul m n := by simp [D.deltaLogGp_mul] }

/-- $`\delta_{\log}(1 \otimes n)` is the image of the extension of $`\delta_{\log}` to $`M^{gp}`. -/
@[simp]
theorem deltaLog_extension (n : N) :
    letI := D.extensionDeltaRing hp hN
    (D.extension hp hN).deltaLog n = algebraMap A _ (D.deltaLogGp hp n) :=
  (rfl)

/-- The morphism of $`\delta_{\log}`-rings
$`(A, M) \to (A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)`. -/
noncomputable def toExtension :
    letI := D.extensionDeltaRing hp hN
    Hom D (D.extension hp hN) :=
  letI := D.extensionDeltaRing hp hN
  { ringHom := algebraMap A _
    monoidHom := GrothendieckGroup.of.codRestrict N hN
    map_delta a := (D.delta_extensionDeltaRing_algebraMap hp hN a).symm
    apply_monoidHom m := PrelogPushout.of_comp_apply _ _ m
    deltaLog_monoidHom m := by
      rw [deltaLog_extension, MonoidHom.codRestrict_apply, deltaLogGp_of] }

@[simp]
theorem toExtension_ringHom :
    letI := D.extensionDeltaRing hp hN
    (D.toExtension hp hN).ringHom =
      algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  (rfl)

@[simp]
theorem toExtension_monoidHom :
    letI := D.extensionDeltaRing hp hN
    (D.toExtension hp hN).monoidHom = GrothendieckGroup.of.codRestrict N hN :=
  (rfl)

section Lift

variable {B L : Type*} [CommRing B] [DeltaRing p B] [CommMonoid L] {β : L →* B}
  {E : DeltaLogStructure p β}

/-- For a morphism of $`\delta_{\log}`-rings $`f : (A, M) \to (B, L)` and an extension
{lean}`g : N →* L` of its monoid map, $`\delta_{\log}(g(n)) = f(\delta_{\log}(n))` for the extension
of $`\delta_{\log}` to $`M^{gp}`. -/
theorem deltaLog_apply_eq_deltaLogGp (f : Hom D E) {g : N →* L}
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) (n : N) :
    E.deltaLog (g n) = f.ringHom (D.deltaLogGp hp n) := by
  obtain ⟨a, b, h⟩ := GrothendieckGroup.exists_mul_of_eq_of (n : GrothendieckGroup M)
  have hN' : n * GrothendieckGroup.of.codRestrict N hN b =
      GrothendieckGroup.of.codRestrict N hN a :=
    Subtype.ext h
  have hE := congrArg (fun n => E.deltaLog (g n)) hN'
  simp only [map_mul, hg, E.deltaLog_mul, f.deltaLog_monoidHom] at hE
  have hD := congrArg f.ringHom (D.deltaLogGp_mul_correction hp h)
  rw [map_mul] at hD
  refine ((D.isUnit_correction hp b).map f.ringHom).mul_right_cancel ?_
  rw [hD, map_sub, ← hE, ← f.correction_monoidHom, correction_apply, f.deltaLog_monoidHom]
  ring

/-- The Witt section of $`(A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)` is compatible with a ring
map {lean}`F` out of it that restricts to the ring map of a morphism $`f : (A, M) \to (B, L)` on
{lean}`A` and to $`\beta \circ g` on {lean}`N`. -/
private theorem map_comp_extensionWittSection (f : Hom D E) {g : N →* L}
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m)
    (F : PrelogPushout α (GrothendieckGroup.of.codRestrict N hN) →+* B)
    (hF₁ : ∀ a, F (algebraMap A _ a) = f.ringHom a)
    (hF₂ : ∀ n, F (PrelogPushout.of α _ n) = β (g n)) :
    (TruncatedWittVector.map 2 F).comp (extensionWittSection D hp hN) =
      (wittSection p B).comp F := by
  refine PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)
  · ext i
    fin_cases i <;> simp [extensionWittSection_algebraMap, hF₁]
  · rw [RingHom.comp_apply, RingHom.comp_apply, extensionWittSection_of, extensionWittLog_apply,
      hF₂, E.wittSection_eq_teichmuller_mul_wittLog]
    ext i
    fin_cases i
    · simp [hF₂]
    · simp [hF₁, hF₂, D.deltaLog_apply_eq_deltaLogGp hp hN f hg]

variable {D hp hN}

/-- The factorization of a morphism of $`\delta_{\log}`-rings $`f : (A, M) \to (B, L)` through
$`(A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)`, for an extension {lean}`g : N →* L` of its monoid
map (Koshikawa, Proposition 2.16). Its ring map is induced by {lean}`f` and $`\beta \circ g`, and
its monoid map is {lean}`g`. -/
noncomputable def extensionLift (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    Hom (D.extension hp hN) E :=
  letI := D.extensionDeltaRing hp hN
  { ringHom := PrelogPushout.lift f.ringHom (β.comp g) fun m => by
      rw [MonoidHom.comp_apply, hg, f.apply_monoidHom]
    monoidHom := g
    map_delta := by
      refine ((isDeltaMap_iff_wittSection_comp _).mpr ?_).map_delta
      rw [wittSection_extensionDeltaRing]
      exact (map_comp_extensionWittSection D hp hN f hg _ (PrelogPushout.lift_algebraMap _ _ _)
        (PrelogPushout.lift_of _ _ _)).symm
    apply_monoidHom n := by rw [PrelogPushout.lift_of, MonoidHom.comp_apply]
    deltaLog_monoidHom n := by
      rw [D.deltaLog_apply_eq_deltaLogGp hp hN f hg, deltaLog_extension,
        PrelogPushout.lift_algebraMap] }

/-- The monoid map of {lean}`extensionLift f g hg` is {lean}`g`. -/
@[simp]
theorem extensionLift_monoidHom (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).monoidHom = g :=
  (rfl)

/-- The ring map of {lean}`extensionLift f g hg` restricts to the ring map of {lean}`f` on
{lean}`A`. -/
@[simp]
theorem extensionLift_ringHom_algebraMap (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) (a : A) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).ringHom (algebraMap A _ a) = f.ringHom a :=
  PrelogPushout.lift_algebraMap _ _ _ a

/-- The ring map of {lean}`extensionLift f g hg` sends $`1 \otimes n` to {lean}`β (g n)`. -/
@[simp]
theorem extensionLift_ringHom_of (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) (n : N) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).ringHom (PrelogPushout.of α _ n) = β (g n) :=
  PrelogPushout.lift_of _ _ _ n

/-- The factorization {lean}`extensionLift f g hg` restricts to {lean}`f` along
$`(A, M) \to (A', N)`. -/
@[simp]
theorem extensionLift_comp_toExtension (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).comp (D.toExtension hp hN) = f := by
  let := D.extensionDeltaRing hp hN
  ext x
  · rw [Hom.comp_ringHom, RingHom.comp_apply, toExtension_ringHom,
      extensionLift_ringHom_algebraMap]
  · rw [Hom.comp_monoidHom, MonoidHom.comp_apply, toExtension_monoidHom, extensionLift_monoidHom,
      hg]

/-- Two morphisms of $`\delta_{\log}`-rings out of $`(A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)`
are equal when their monoid maps are equal and their composites with
$`(A, M) \to (A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)` are equal. -/
theorem hom_ext_extension :
    letI := D.extensionDeltaRing hp hN
    ∀ {F G : Hom (D.extension hp hN) E}, F.comp (D.toExtension hp hN) =
      G.comp (D.toExtension hp hN) → F.monoidHom = G.monoidHom → F = G := by
  let := D.extensionDeltaRing hp hN
  intro F G h₁ h₂
  refine Hom.ext (PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)) h₂
  · have h := congr($(congrArg Hom.ringHom h₁) a)
    rwa [Hom.comp_ringHom, Hom.comp_ringHom, RingHom.comp_apply, RingHom.comp_apply,
      toExtension_ringHom] at h
  · rw [← F.apply_monoidHom, ← G.apply_monoidHom, h₂]

/-- Uniqueness of the factorization through $`(A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N], N)`
(Koshikawa, Proposition 2.16). -/
theorem eq_extensionLift (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    ∀ F : Hom (D.extension hp hN) E, F.comp (D.toExtension hp hN) = f → F.monoidHom = g →
      F = extensionLift f g hg := by
  let := D.extensionDeltaRing hp hN
  intro F hF hFg
  exact hom_ext_extension (by rw [hF, extensionLift_comp_toExtension]) hFg

end Lift

end DeltaLogStructure

end TauCeti
