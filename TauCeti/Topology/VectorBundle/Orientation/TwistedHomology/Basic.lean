/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Constant
public import TauCeti.AlgebraicTopology.Singular.Twisted.Sign
public import TauCeti.Topology.VectorBundle.Orientation.LocalSystem
import TauCeti.RingTheory.Ideal.Quotient.LinearEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeroth homology with coefficients in the orientation local system

Let $`E \to B` be a real vector bundle over a connected base and $`o(E)` its orientation local
system ({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`), whose fibre over $`b` is a
copy of $`R` with the two orientations of $`E_b` as its generators. Its zeroth homology
$`H_0(B; o(E))` sees whether $`E` is orientable:

* if $`E` has an orientation, it trivializes $`o(E)`, and if moreover $`B` is path-connected,
  $`H_0(B; o(E)) \cong R` ({forward}`TauCeti.VectorBundleOrientation.twistedHomology₀Equiv`); this
  identification sends the class of an element of any fibre to its value at the chosen
  orientation of that fibre;
* if $`E` is not orientable and $`B` is locally path-connected, some loop reverses the orientation
  of a fibre
  ({name (full := TauCeti.VectorBundleOrientationCover.exists_monodromyRepresentation_signLocalSystem_eq_neg_one)}`VectorBundleOrientationCover.exists_monodromyRepresentation_signLocalSystem_eq_neg_one`),
  and $`H_0(B; o(E)) \cong R / 2R`
  ({forward}`TauCeti.VectorBundleOrientationCover.twistedHomology₀EquivQuotientTwo`); this
  identification sends the class of an element of any fibre to the residue of its value at either
  orientation of that fibre.

When $`2 \ne 0` in $`R` and $`B` is locally path-connected, $`H_0(B; o(E))` is therefore isomorphic
to $`R` exactly when $`E` is orientable
({forward}`TauCeti.VectorBundleOrientation.nonempty_iff_nonempty_twistedHomology₀_linearEquiv`);
with integer coefficients it is $`\mathbb{Z}` or $`\mathbb{Z}/2`. For instance, for the Möbius line
over the circle, which is not orientable, it is $`\mathbb{Z}/2`, not the $`\mathbb{Z}` of constant
coefficients. This group is the coefficient group in the bottom degree of the Thom isomorphism
$`H_{n+r}(E, E_0; \mathbb{Z}) \cong H_n(B; o(E))` of a rank $`r` bundle, for instance across the
level of a Morse–Bott critical submanifold, where $`E` is its negative normal bundle.

## Main definitions

* {forward}`TauCeti.VectorBundleOrientation.twistedHomology₀Equiv`: $`H_0(B; o(E)) \cong R` for an
  oriented bundle over a path-connected base.
* {forward}`TauCeti.VectorBundleOrientationCover.twistedHomology₀EquivQuotientTwo`:
  $`H_0(B; o(E)) \cong R / 2R` for a non-orientable bundle over a connected, locally path-connected
  base.

## Main results

* {forward}`TauCeti.VectorBundleOrientation.nonempty_iff_nonempty_twistedHomology₀_linearEquiv`: if
  $`2 \ne 0` in $`R`, a bundle over a connected, locally path-connected base is orientable exactly
  when $`H_0(B; o(E); R) \cong R`.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.H (the orientation system and zeroth homology with
  local coefficients).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the orientation double cover and twisted coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

universe u uB uE uι

variable {B : Type uB} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type uE} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type uι} [Fintype ι] {R : Type u} [CommRing R] (hι : Fintype.card ι = finrank ℝ F)

namespace TauCeti

open LocalCoefficientSystem

namespace VectorBundleOrientationCover

/-- *Zeroth homology of a non-orientable orientation system.* Over a connected, locally
path-connected base, if {lean}`E` is not orientable, $`H_0(B; o(E)) \cong R / 2R`. It sends the
class of an element of the fibre over any point $`b'` to the residue of its value at either
orientation of $`E_b'`; the orientation {lean}`o` of $`E_b` is only used in the construction
({forward}`twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀`,
{forward}`twistedHomology₀EquivQuotientTwo_eq`). -/
def twistedHomology₀EquivQuotientTwo [ConnectedSpace B] [LocallyPathConnectedSpace B]
    (h : IsEmpty (VectorBundleOrientation F E ι)) {b : B} (o : Orientation ℝ (E b) ι) :
    twistedHomology.{u, uB, max uE uι u} (signLocalSystem F E R hι) 0 ≃ₗ[R]
      R ⧸ Ideal.span {(2 : R)} :=
  haveI : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  LocalCoefficientSystem.twistedHomology₀EquivQuotientTwo.{u, uB, max uE uι u} _ b
    (monodromyRepresentation_signLocalSystem_eq_one_or_eq_neg_one hι b)
    (exists_monodromyRepresentation_signLocalSystem_eq_neg_one hι h b).choose_spec ≪≫ₗ
    Submodule.Quotient.equiv _ _ (signLocalSystemFiberEquiv hι o) (by simp [Submodule.map_smul''])

/-- The identification of $`H_0(B; o(E))` with $`R / 2R` sends the class of an element of the fibre
over {lean}`b` to the residue of its value at {lean}`o`. -/
@[simp]
theorem twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀_self [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h : IsEmpty (VectorBundleOrientation F E ι)) {b : B}
    (o : Orientation ℝ (E b) ι) (a : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b)) :
    twistedHomology₀EquivQuotientTwo hι h o (ιTwistedHomology₀ (signLocalSystem F E R hι) b a) =
      Ideal.Quotient.mk _ (signLocalSystemFiberEquiv hι o a) := by
  have : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  rw [twistedHomology₀EquivQuotientTwo, LinearEquiv.trans_apply,
    LocalCoefficientSystem.twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀.{u, uB, max uE uι u}]
  simp

/-- The identification of $`H_0(B; o(E))` with $`R / 2R` sends the class of an element of the fibre
over any point {lean}`b'` to the residue of its value at any orientation {lean}`o'` of $`E_b'`. -/
theorem twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀ [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h : IsEmpty (VectorBundleOrientation F E ι)) {b b' : B}
    (o : Orientation ℝ (E b) ι) (o' : Orientation ℝ (E b') ι)
    (a : (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b')) :
    twistedHomology₀EquivQuotientTwo hι h o (ιTwistedHomology₀ (signLocalSystem F E R hι) b' a) =
      Ideal.Quotient.mk _ (signLocalSystemFiberEquiv hι o' a) := by
  have : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  -- Transport `a` to `b` along a path `γ`. This changes its value by a sign, which vanishes
  -- modulo `2`.
  let γ : FundamentalGroupoid.mk b' ⟶ FundamentalGroupoid.mk b :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b' b)
  rw [← map_ιTwistedHomology₀_apply.{u, uB, max uE uι u} _ γ a,
    twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀_self,
    signLocalSystemFiberEquiv_apply, signLocalSystemObjEquiv_map_apply]
  -- The lift of `γ⁻¹` starting at `o` ends at `o'` or at `-o'`.
  set e := (isCoveringMap_proj hι).monodromy (inv γ)
    (⟨⟨b, o⟩, rfl⟩ : (proj ⁻¹' {b} : Set (VectorBundleOrientationCover F E ι)))
  rcases eq_or_eq_deck hι (p := ⟨b', o'⟩) (q := e.val) e.property with he | he
  · rw [show e = ⟨⟨b', o'⟩, rfl⟩ from Subtype.ext he, ← signLocalSystemFiberEquiv_apply]
  · rw [show e = ⟨⟨b', -o'⟩, rfl⟩ from Subtype.ext (he.trans (deck_apply _)),
      ← signLocalSystemFiberEquiv_apply, signLocalSystemFiberEquiv_neg, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.2 ⟨-signLocalSystemFiberEquiv hι o' a, by ring⟩

/-- The inverse identification sends the residue of {lean}`r` to the class of the element of the
fibre over {lean}`b` whose value at {lean}`o` is {lean}`r`. -/
@[simp]
theorem twistedHomology₀EquivQuotientTwo_symm_mk_self [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h : IsEmpty (VectorBundleOrientation F E ι)) {b : B}
    (o : Orientation ℝ (E b) ι) (r : R) :
    (twistedHomology₀EquivQuotientTwo hι h o).symm (Ideal.Quotient.mk _ r) =
      ιTwistedHomology₀ (signLocalSystem F E R hι) b ((signLocalSystemFiberEquiv hι o).symm r) :=
  (LinearEquiv.symm_apply_eq _).2 (by
    rw [twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀_self, LinearEquiv.apply_symm_apply])

/-- The inverse identification sends the residue of {lean}`r` to the class of the element of the
fibre over any point {lean}`b'` whose value at any orientation {lean}`o'` of $`E_b'` is {lean}`r`.
-/
theorem twistedHomology₀EquivQuotientTwo_symm_mk [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h : IsEmpty (VectorBundleOrientation F E ι)) {b b' : B}
    (o : Orientation ℝ (E b) ι) (o' : Orientation ℝ (E b') ι) (r : R) :
    (twistedHomology₀EquivQuotientTwo hι h o).symm (Ideal.Quotient.mk _ r) =
      ιTwistedHomology₀ (signLocalSystem F E R hι) b' ((signLocalSystemFiberEquiv hι o').symm r) :=
  (LinearEquiv.symm_apply_eq _).2 (by
    rw [twistedHomology₀EquivQuotientTwo_ιTwistedHomology₀ hι h o o',
      LinearEquiv.apply_symm_apply])

/-- The identification of $`H_0(B; o(E))` with $`R / 2R` does not depend on the point and
orientation used to construct it. -/
theorem twistedHomology₀EquivQuotientTwo_eq [ConnectedSpace B] [LocallyPathConnectedSpace B]
    (h : IsEmpty (VectorBundleOrientation F E ι)) {b b' : B} (o : Orientation ℝ (E b) ι)
    (o' : Orientation ℝ (E b') ι) :
    twistedHomology₀EquivQuotientTwo (R := R) hι h o = twistedHomology₀EquivQuotientTwo hι h o' :=
  LinearEquiv.symm_bijective.injective <| LinearEquiv.ext fun r ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [twistedHomology₀EquivQuotientTwo_symm_mk hι h o o' r,
      twistedHomology₀EquivQuotientTwo_symm_mk_self]

end VectorBundleOrientationCover

namespace VectorBundleOrientation

/-- *Zeroth homology of an oriented orientation system.* Over a path-connected base, an orientation
{lean}`o` of {lean}`E` identifies $`H_0(B; o(E))` with {lean}`R`. It sends the class of an element
of the fibre over any point $`b'` to its value at the orientation $`o(b')` of $`E_b'`; the basepoint
{lean}`b` is only used in the construction ({forward}`twistedHomology₀Equiv_ιTwistedHomology₀`,
{forward}`twistedHomology₀Equiv_eq`). -/
def twistedHomology₀Equiv [PathConnectedSpace B] (o : VectorBundleOrientation F E ι) (b : B) :
    twistedHomology.{u, uB, max uE uι u} (VectorBundleOrientationCover.signLocalSystem F E R hι) 0
      ≃ₗ[R] R :=
  haveI := isTrivial_monodromyRepresentation_of_iso_constant (signLocalSystemIso (R := R) hι o) b
  twistedHomology₀EquivOfIsTrivial.{u, uB, max uE uι u} _ b ≪≫ₗ
    VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b)

omit [FiniteDimensional ℝ F] in
/-- The identification of $`H_0(B; o(E))` with {lean}`R` given by {lean}`o` sends the class of an
element of the fibre over any point {lean}`b'` to its value at the orientation {lean}`o b'`. In
particular, it does not depend on the basepoint {lean}`b`. -/
@[simp]
theorem twistedHomology₀Equiv_ιTwistedHomology₀ [PathConnectedSpace B]
    (o : VectorBundleOrientation F E ι) (b b' : B)
    (a : (VectorBundleOrientationCover.signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b')) :
    twistedHomology₀Equiv hι o b
      (ιTwistedHomology₀ (VectorBundleOrientationCover.signLocalSystem F E R hι) b' a) =
      VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b') a := by
  have := isTrivial_monodromyRepresentation_of_iso_constant (signLocalSystemIso (R := R) hι o) b
  -- Transport `a` to the basepoint along a path `γ`; transport factors through the
  -- trivialization given by `o`.
  let γ : FundamentalGroupoid.mk b' ⟶ FundamentalGroupoid.mk b :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b' b)
  rw [← map_ιTwistedHomology₀_apply.{u, uB, max uE uι u} _ γ a, twistedHomology₀Equiv,
    LinearEquiv.trans_apply, twistedHomology₀EquivOfIsTrivial_ιTwistedHomology₀,
    map_eq_of_iso_constant (signLocalSystemIso hι o) γ]
  exact congrArg ULift.down ((signLocalSystemIso_hom_app_apply hι o b _).symm.trans
    ((((signLocalSystemIso hι o).app _).inv_hom_id_apply _).trans
      (signLocalSystemIso_hom_app_apply hι o b' a)))

omit [FiniteDimensional ℝ F] in
/-- The inverse identification sends {lean}`r` to the class of the element of the fibre over any
point {lean}`b'` whose value at the orientation {lean}`o b'` is {lean}`r`. -/
theorem twistedHomology₀Equiv_symm_apply [PathConnectedSpace B]
    (o : VectorBundleOrientation F E ι) (b b' : B) (r : R) :
    (twistedHomology₀Equiv hι o b).symm r =
      ιTwistedHomology₀ (VectorBundleOrientationCover.signLocalSystem F E R hι) b'
        ((VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b')).symm r) :=
  (LinearEquiv.symm_apply_eq _).2 (by
    rw [twistedHomology₀Equiv_ιTwistedHomology₀, LinearEquiv.apply_symm_apply])

omit [FiniteDimensional ℝ F] in
/-- The inverse identification sends {lean}`r` to the class of the element of the fibre over
{lean}`b` whose value at the orientation {lean}`o b` is {lean}`r`. -/
@[simp]
theorem twistedHomology₀Equiv_symm_apply_self [PathConnectedSpace B]
    (o : VectorBundleOrientation F E ι) (b : B) (r : R) :
    (twistedHomology₀Equiv hι o b).symm r =
      ιTwistedHomology₀ (VectorBundleOrientationCover.signLocalSystem F E R hι) b
        ((VectorBundleOrientationCover.signLocalSystemFiberEquiv hι (o b)).symm r) :=
  twistedHomology₀Equiv_symm_apply hι o b b r

omit [FiniteDimensional ℝ F] in
/-- The identification of $`H_0(B; o(E))` with {lean}`R` given by {lean}`o` does not depend on the
basepoint used to construct it. -/
theorem twistedHomology₀Equiv_eq [PathConnectedSpace B] (o : VectorBundleOrientation F E ι)
    (b b' : B) :
    twistedHomology₀Equiv (R := R) hι o b = twistedHomology₀Equiv hι o b' :=
  LinearEquiv.symm_bijective.injective <| LinearEquiv.ext fun r ↦ by
    rw [twistedHomology₀Equiv_symm_apply hι o b b r, twistedHomology₀Equiv_symm_apply hι o b' b r]

/-- *Orientability from zeroth twisted homology.* If $`2 \ne 0` in {lean}`R`, a real vector bundle
over a connected, locally path-connected base is orientable exactly when the zeroth homology of its
orientation local system with coefficients in {lean}`R` is isomorphic to {lean}`R`. Otherwise it is
$`R / 2R` ({name}`TauCeti.VectorBundleOrientationCover.twistedHomology₀EquivQuotientTwo`). -/
theorem nonempty_iff_nonempty_twistedHomology₀_linearEquiv [ConnectedSpace B]
    [LocallyPathConnectedSpace B] (h2 : (2 : R) ≠ 0) :
    Nonempty (VectorBundleOrientation F E ι) ↔
      Nonempty (twistedHomology.{u, uB, max uE uι u}
        (VectorBundleOrientationCover.signLocalSystem F E R hι) 0 ≃ₗ[R] R) := by
  have : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  refine ⟨fun ⟨o⟩ ↦ ⟨twistedHomology₀Equiv hι o b⟩, fun ⟨φ⟩ ↦ ?_⟩
  by_contra h
  obtain ⟨q, -⟩ := VectorBundleOrientationCover.surjective_proj (F := F) (E := E) hι b
  -- Otherwise `H₀(B; o(E)) ≅ R ⧸ 2R`, which is not isomorphic to `R` since `2R ≠ 0`.
  exact h2 (Ideal.span_singleton_eq_bot.1 (Ideal.nonempty_quotient_linearEquiv_self_iff.1
    ⟨(VectorBundleOrientationCover.twistedHomology₀EquivQuotientTwo hι (not_nonempty_iff.1 h)
      q.orientation).symm ≪≫ₗ φ⟩))

end VectorBundleOrientation

end TauCeti
