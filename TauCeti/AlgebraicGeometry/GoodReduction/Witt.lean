/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Domain
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import TauCeti.RingTheory.WittVector.PadicInt
import scripts.DocRoles

set_option doc.verso true

/-!
# Good reduction over the unramified Witt ring

Let $`X` be a scheme over $`\operatorname{Spec} \mathbb{Q}` and $`p` a prime. Write $`W` for the
ring of Witt vectors of an algebraic closure of $`\mathbb{F}_p`, the complete unramified discrete
valuation ring with algebraically closed residue field of characteristic $`p`, and
$`K = \operatorname{Frac} W` for its fraction field. We say that $`X` has _Witt good reduction at
$`p`_ if, after extending scalars along the (unique) ring map $`\mathbb{Q} \to K`, it becomes
isomorphic over $`K` to the generic fibre of a smooth proper $`W`-scheme. It has _everywhere Witt
good reduction_ if this holds at every prime, including $`2`. The models at different primes are
independent witnesses: no common model, polarization or compatibility between primes is part of the
definition.

This is the local hypothesis of Fontaine's theorem that a smooth proper $`\mathbb{Q}`-scheme with
good reduction at every prime has $`H^j(X, \Omega^i) = 0` for $`i \ne j` and $`i + j \le 3`. Working
over $`W` rather than over $`\mathbb{Z}_p` asks for a model only after the maximal unramified
extension, completed; a smooth proper model over $`\mathbb{Z}_p`, or over $`\mathbb{Z}`, gives such
a model by base change. A model which only exists after a ramified extension of $`\mathbb{Q}_p` does
not qualify.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.HasWittGoodReductionAt` $`f` $`p`: the scalar extension of
  $`f : X \longrightarrow \operatorname{Spec} \mathbb{Q}` to $`\operatorname{Frac} W` is the generic
  fibre of a smooth proper $`W`-scheme.
* {forward_lean}`TauCeti.AlgebraicGeometry.HasEverywhereWittGoodReduction f`: Witt good reduction at
  every prime.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.HasEverywhereWittGoodReduction.hasWittGoodReductionAt`:
  everywhere Witt good reduction gives Witt good reduction at each prime.
* {forward}`TauCeti.AlgebraicGeometry.hasWittGoodReductionAt_iff`: the definition, for a given ring
  map $`\mathbb{Q} \to \operatorname{Frac} W`; any two such maps agree.
* {forward}`TauCeti.AlgebraicGeometry.hasWittGoodReductionAt_iff_exists_isPullback`: Witt good
  reduction means that one scheme over $`\operatorname{Frac} W` is the base change both of $`X` and
  of a smooth proper $`W`-scheme.
* {forward}`TauCeti.AlgebraicGeometry.hasWittGoodReductionAt_iff_exists_model`: Witt good reduction
  means that $`X \times_{\mathbb{Q}} \operatorname{Frac} W` has a smooth proper model over $`W`, as
  a {name}`TauCeti.Model`.
* {forward}`TauCeti.AlgebraicGeometry.HasWittGoodReductionAt.of_isPullback`: a smooth proper model
  over a ring $`R` whose base change to a ring $`L` is $`X \times_{\mathbb{Q}} L` gives Witt good
  reduction, as soon as $`R \to L` maps compatibly to $`W \to \operatorname{Frac} W`.
* {forward}`TauCeti.AlgebraicGeometry.HasWittGoodReductionAt.of_padicInt`: a smooth proper
  $`\mathbb{Z}_p`-scheme whose generic fibre is $`X \times_{\mathbb{Q}} \mathbb{Q}_p` gives Witt
  good reduction at $`p`.
* {forward}`TauCeti.AlgebraicGeometry.HasEverywhereWittGoodReduction.of_int`: the generic fibre of a
  smooth proper $`\mathbb{Z}`-scheme has everywhere Witt good reduction.
* {forward}`TauCeti.AlgebraicGeometry.hasWittGoodReductionAt_iff_of_iso`,
  {forward}`TauCeti.AlgebraicGeometry.hasEverywhereWittGoodReduction_iff_of_iso`: both properties
  are invariant under isomorphism of schemes over $`\mathbb{Q}`.
* {forward}`TauCeti.AlgebraicGeometry.hasEverywhereWittGoodReduction_id`:
  $`\operatorname{Spec} \mathbb{Q}` has everywhere Witt good reduction.

## References

* J.-M. Fontaine, _Schémas propres et lisses sur Z_, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; Theorem 1 and Remark (a).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X X' : Scheme.{0}} (f : X ⟶ Spec (.of ℚ)) (p : ℕ) [Fact p.Prime]

/-- *Witt good reduction at {lean}`p`.* A scheme
$`f : X \longrightarrow \operatorname{Spec} \mathbb{Q}` has Witt good reduction at the prime
{lean}`p` if, for some (equivalently, the unique) ring map $`a : \mathbb{Q} \to K` to the fraction
field $`K` of the ring $`W` of Witt vectors of an algebraic closure of $`\mathbb{F}_p`, there is a
smooth proper scheme $`g : Y \longrightarrow \operatorname{Spec} W` and an isomorphism of
$`K`-schemes between the scalar extension $`X \times_{\mathbb{Q}} K` and the generic fibre
$`Y \times_W K`. -/
def HasWittGoodReductionAt : Prop :=
  ∃ (a : ℚ →+* FractionRing (WittVector p (AlgebraicClosure (ZMod p)))) (Y : Scheme.{0})
    (g : Y ⟶ Spec (.of (WittVector p (AlgebraicClosure (ZMod p))))), Smooth g ∧ IsProper g ∧
    ∃ e : pullback f (Spec.map (CommRingCat.ofHom a)) ≅
        pullback g (Spec.map (CommRingCat.ofHom (algebraMap _ (FractionRing _)))),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _

/-- *Everywhere Witt good reduction.* A scheme
$`f : X \longrightarrow \operatorname{Spec} \mathbb{Q}` has everywhere Witt good reduction if it has
Witt good reduction at every prime $`p`, including $`2`. The smooth proper models at the different
primes are independent of each other. -/
def HasEverywhereWittGoodReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], HasWittGoodReductionAt f p

variable {f p}

/-- Everywhere Witt good reduction is Witt good reduction at every prime. -/
theorem hasEverywhereWittGoodReduction_iff :
    HasEverywhereWittGoodReduction f ↔ ∀ (p : ℕ) [Fact p.Prime], HasWittGoodReductionAt f p :=
  Iff.rfl

/-- A scheme with everywhere Witt good reduction has Witt good reduction at each prime {lean}`q`. -/
theorem HasEverywhereWittGoodReduction.hasWittGoodReductionAt
    (hf : HasEverywhereWittGoodReduction f) (q : ℕ) [Fact q.Prime] :
    HasWittGoodReductionAt f q :=
  hf q

/-- Witt good reduction at {lean}`p`, for a given ring map
$`a : \mathbb{Q} \to \operatorname{Frac} W`, where $`W` is the ring of Witt vectors of an algebraic
closure of $`\mathbb{F}_p`: such a map is unique, so the existential quantifier over it in the
definition may be replaced by any choice. -/
theorem hasWittGoodReductionAt_iff
    (a : ℚ →+* FractionRing (WittVector p (AlgebraicClosure (ZMod p)))) :
    HasWittGoodReductionAt f p ↔
      ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (WittVector p (AlgebraicClosure (ZMod p))))),
        Smooth g ∧ IsProper g ∧
        ∃ e : pullback f (Spec.map (CommRingCat.ofHom a)) ≅
            pullback g (Spec.map (CommRingCat.ofHom (algebraMap _ (FractionRing _)))),
          e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  refine ⟨fun ⟨a', h⟩ ↦ ?_, fun h ↦ ⟨a, h⟩⟩
  rwa [Subsingleton.elim a' a] at h

/-- *Witt good reduction through pullback squares.* For a ring map $`a : \mathbb{Q} \to K`, where
$`K = \operatorname{Frac} W` and $`W` is the ring of Witt vectors of an algebraic closure of
$`\mathbb{F}_p`, the scheme {lean}`X` has Witt good reduction at {lean}`p` exactly when there are a
smooth proper scheme $`g : Y \longrightarrow \operatorname{Spec} W` and a scheme
$`s : X_K \longrightarrow \operatorname{Spec} K` which is the base change of {lean}`X` along
$`\operatorname{Spec} a` and of $`Y` along
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} W`. -/
theorem hasWittGoodReductionAt_iff_exists_isPullback
    (a : ℚ →+* FractionRing (WittVector p (AlgebraicClosure (ZMod p)))) :
    HasWittGoodReductionAt f p ↔
      ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (WittVector p (AlgebraicClosure (ZMod p))))),
        Smooth g ∧ IsProper g ∧
        ∃ (XK : Scheme.{0}) (h : XK ⟶ X) (φ : XK ⟶ Y)
          (s : XK ⟶ Spec (.of (FractionRing (WittVector p (AlgebraicClosure (ZMod p)))))),
          IsPullback h s f (Spec.map (CommRingCat.ofHom a)) ∧
            IsPullback φ s g (Spec.map (CommRingCat.ofHom (algebraMap _ (FractionRing _)))) := by
  rw [hasWittGoodReductionAt_iff a]
  constructor
  · rintro ⟨Y, g, hs, hp, e, he⟩
    refine ⟨Y, g, hs, hp, _, pullback.fst _ _, e.hom ≫ pullback.fst _ _, pullback.snd _ _,
      .of_hasPullback _ _, .of_iso_pullback ⟨?_⟩ e rfl he⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  · rintro ⟨Y, g, hs, hp, XK, h, φ, s, hX, hY⟩
    exact ⟨Y, g, hs, hp, hX.isoPullback.symm ≪≫ hY.isoPullback, by simp⟩

/-- *Witt good reduction through models.* For a ring map $`a : \mathbb{Q} \to K`, where
$`K = \operatorname{Frac} W` and $`W` is the ring of Witt vectors of an algebraic closure of
$`\mathbb{F}_p`, the scheme {lean}`X` has Witt good reduction at {lean}`p` exactly when the scalar
extension $`X \times_{\mathbb{Q}} K` has a smooth proper model over the discrete valuation ring
$`W`, in the sense of {name}`TauCeti.Model`. -/
theorem hasWittGoodReductionAt_iff_exists_model
    (a : ℚ →+* FractionRing (WittVector p (AlgebraicClosure (ZMod p)))) :
    HasWittGoodReductionAt f p ↔
      ∃ M : Model (WittVector p (AlgebraicClosure (ZMod p)))
          (FractionRing (WittVector p (AlgebraicClosure (ZMod p))))
          (pullback f (Spec.map (CommRingCat.ofHom a))) (pullback.snd _ _),
        Smooth M.toBase ∧ M.IsProper := by
  rw [hasWittGoodReductionAt_iff a]
  constructor
  · rintro ⟨Y, g, hs, hp, e, he⟩
    exact ⟨⟨Y, g, inferInstance, inferInstance, inferInstance, inferInstance,
      Over.isoMk e.symm (by simp [← he])⟩, hs, hp⟩
  · rintro ⟨M, hs, hp⟩
    exact ⟨M.total, M.toBase, hs, hp, (Over.forget _).mapIso M.genericFiberIso.symm,
      by simpa using Over.w M.genericFiberIso.inv⟩

/-- *Models over a ring give Witt good reduction.* Let {lean}`R` be a ring with maps $`i : R \to L`
to a $`\mathbb{Q}`-algebra {lean}`L` (through $`a : \mathbb{Q} \to L`) and $`j : R \to W`, where
$`W` is the ring of Witt vectors of an algebraic closure of $`\mathbb{F}_p`, and let
$`k : L \to \operatorname{Frac} W` be compatible with them. If
$`g : Y \longrightarrow \operatorname{Spec} R` is smooth and proper and the base change
$`X \times_{\mathbb{Q}} L` is the generic fibre $`Y \times_R L`, then {lean}`X` has Witt good
reduction at {lean}`p`: base change {lean}`Y` along {lean}`j`. -/
theorem HasWittGoodReductionAt.of_isPullback {R L : Type} [CommRing R] [CommRing L]
    (a : ℚ →+* L) (i : R →+* L) (j : R →+* WittVector p (AlgebraicClosure (ZMod p)))
    (k : L →+* FractionRing (WittVector p (AlgebraicClosure (ZMod p))))
    (hk : k.comp i = (algebraMap (WittVector p (AlgebraicClosure (ZMod p)))
      (FractionRing (WittVector p (AlgebraicClosure (ZMod p))))).comp j)
    {Y XL : Scheme.{0}} (g : Y ⟶ Spec (.of R)) [Smooth g] [IsProper g]
    (h : XL ⟶ X) (φ : XL ⟶ Y) (s : XL ⟶ Spec (.of L))
    (hX : IsPullback h s f (Spec.map (CommRingCat.ofHom a)))
    (hY : IsPullback φ s g (Spec.map (CommRingCat.ofHom i))) :
    HasWittGoodReductionAt f p := by
  set b := Spec.map (CommRingCat.ofHom (algebraMap (WittVector p (AlgebraicClosure (ZMod p)))
    (FractionRing (WittVector p (AlgebraicClosure (ZMod p))))))
  set sk := Spec.map (CommRingCat.ofHom k)
  -- the square `Spec K ⟶ Spec L ⟶ Spec R` agrees with `Spec K ⟶ Spec W ⟶ Spec R`
  have hsk : sk ≫ Spec.map (CommRingCat.ofHom i) = b ≫ Spec.map (CommRingCat.ofHom j) := by
    simp only [sk, b, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hk]
  -- the base change of `X_L` to `K` is the base change of `X`, and of `Y`, to `K`
  have hXK := (IsPullback.of_hasPullback s sk).paste_horiz hX
  have hYK := (IsPullback.of_hasPullback s sk).paste_horiz hY
  rw [hsk] at hYK
  rw [hasWittGoodReductionAt_iff_exists_isPullback (k.comp a)]
  refine ⟨_, pullback.snd g (Spec.map (CommRingCat.ofHom j)), inferInstance, inferInstance, _,
    pullback.fst s sk ≫ h, pullback.lift (pullback.fst s sk ≫ φ) (pullback.snd s sk ≫ b)
      (by simpa using hYK.w), pullback.snd s sk, ?_, ?_⟩
  · rwa [CommRingCat.ofHom_comp, Spec.map_comp]
  · exact IsPullback.of_right (by simpa using hYK) (by simp [b]) (.of_hasPullback _ _)

/-- *A smooth proper $`\mathbb{Z}_p`-model gives Witt good reduction at {lean}`p`.* If
$`X \times_{\mathbb{Q}} \mathbb{Q}_p` is the generic fibre of a smooth proper scheme
$`g : Y \longrightarrow \operatorname{Spec} \mathbb{Z}_p`, then {lean}`X` has Witt good reduction at
{lean}`p`: the base change of {lean}`Y` along $`\mathbb{Z}_p = W(\mathbb{F}_p) \to W` is a model
over the ring $`W` of Witt vectors of an algebraic closure of $`\mathbb{F}_p`. -/
theorem HasWittGoodReductionAt.of_padicInt {Y XL : Scheme.{0}} (g : Y ⟶ Spec (.of ℤ_[p]))
    [Smooth g] [IsProper g] (h : XL ⟶ X) (φ : XL ⟶ Y) (s : XL ⟶ Spec (.of ℚ_[p]))
    (hX : IsPullback h s f (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p]))))
    (hY : IsPullback φ s g (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))) :
    HasWittGoodReductionAt f p := by
  -- `ℤₚ → W` is injective, so it extends to the fraction fields
  have hj : Function.Injective ((algebraMap _
      (FractionRing (WittVector p (AlgebraicClosure (ZMod p))))).comp
        (TauCeti.WittVector.padicIntHom p (AlgebraicClosure (ZMod p)))) :=
    (IsFractionRing.injective _ _).comp
      (TauCeti.WittVector.padicIntHom_injective p (AlgebraicClosure (ZMod p)))
  exact .of_isPullback _ _ (TauCeti.WittVector.padicIntHom p _) (IsFractionRing.lift hj)
    (IsLocalization.lift_comp _) g h φ s hX hY

/-- *The generic fibre of a smooth proper $`\mathbb{Z}`-scheme has everywhere Witt good reduction.*
If {lean}`X` is the base change of a smooth proper scheme
$`g : Y \longrightarrow \operatorname{Spec} \mathbb{Z}` along
$`\operatorname{Spec} \mathbb{Q} \longrightarrow \operatorname{Spec} \mathbb{Z}`, then {lean}`X` has
Witt good reduction at every prime. -/
theorem HasEverywhereWittGoodReduction.of_int {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℤ))
    [Smooth g] [IsProper g] (φ : X ⟶ Y)
    (hY : IsPullback φ f g (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))) :
    HasEverywhereWittGoodReduction f := by
  intro p _
  exact .of_isPullback (RingHom.id ℚ) (algebraMap ℤ ℚ) (Int.castRingHom _) (algebraMap ℚ _)
    (RingHom.ext_int _ _) g (𝟙 X) φ f (by simpa using IsPullback.of_id_fst) hY

variable {f' : X' ⟶ Spec (.of ℚ)}

/-- Witt good reduction at {lean}`p` transfers along an isomorphism of schemes over $`\mathbb{Q}`.
-/
theorem HasWittGoodReductionAt.of_iso (e : X ≅ X') (he : e.hom ≫ f' = f)
    (hf' : HasWittGoodReductionAt f' p) : HasWittGoodReductionAt f p := by
  obtain ⟨a, -⟩ := id hf'
  obtain ⟨Y, g, hs, hp, XK, h, φ, s, hX, hY⟩ :=
    (hasWittGoodReductionAt_iff_exists_isPullback a).1 hf'
  refine (hasWittGoodReductionAt_iff_exists_isPullback a).2 ⟨Y, g, hs, hp, XK, h ≫ e.inv, φ, s,
    hX.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_, hY⟩ <;> simp [← he]

/-- Witt good reduction at {lean}`p` is invariant under isomorphism of schemes over $`\mathbb{Q}`.
-/
theorem hasWittGoodReductionAt_iff_of_iso (e : X ≅ X') (he : e.hom ≫ f' = f) :
    HasWittGoodReductionAt f p ↔ HasWittGoodReductionAt f' p :=
  ⟨.of_iso e.symm (by simp [← he]), .of_iso e he⟩

/-- Everywhere Witt good reduction is invariant under isomorphism of schemes over $`\mathbb{Q}`. -/
theorem hasEverywhereWittGoodReduction_iff_of_iso (e : X ≅ X') (he : e.hom ≫ f' = f) :
    HasEverywhereWittGoodReduction f ↔ HasEverywhereWittGoodReduction f' :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ hasWittGoodReductionAt_iff_of_iso e he

/-- $`\operatorname{Spec} \mathbb{Q}` has everywhere Witt good reduction, as the generic fibre of
$`\operatorname{Spec} \mathbb{Z}`. -/
theorem hasEverywhereWittGoodReduction_id : HasEverywhereWittGoodReduction (𝟙 (Spec (.of ℚ))) :=
  .of_int (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
    (IsPullback.of_vert_isIso ⟨by simp⟩)

end TauCeti.AlgebraicGeometry
