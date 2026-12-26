/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.Ring.Iterate
public import TauCeti.RingTheory.DeltaRing.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# The direct perfection of a $`\delta`-ring

For a $`\delta`-ring $`A` with Frobenius lift $`\varphi`, the direct limit
$`\operatorname{colim}_{\varphi} A` of $`A \to A \to A \to \cdots` along $`\varphi`
({forward}`TauCeti.DeltaRing.ColimPerfection`) is the iterate colimit {name}`RingHom.IterateColimit`
of $`\operatorname{frobenius}(p, A)`, whose general API it uses. Write
$`\operatorname{mk}(n) : A \to \operatorname{colim}_{\varphi} A` for the map from the $`n`-th stage
({name}`RingHom.IterateColimit.mk`), so that $`mk (n + 1) (\varphi x) = mk n x`, and
$`\operatorname{of} = \operatorname{mk}(0)`. Since $`\varphi` commutes with $`\delta`
({name}`TauCeti.DeltaRing.delta_frobenius`), the stagewise $`\delta` is compatible with the
transition maps, so $`\operatorname{colim}_{\varphi} A` is a $`\delta`-ring and each
$`\operatorname{mk}(n)` is a $`\delta`-map. Its Frobenius lift is the automorphism
{name}`RingHom.IterateColimit.ringEquiv` induced by $`\varphi`, so
$`\operatorname{colim}_{\varphi} A` is a perfect $`\delta`-ring.

By Remark 2.27 of Bhatt and Scholze, $`\operatorname{colim}_{\varphi}` is left adjoint to the
inclusion of perfect $`\delta`-rings into $`\delta`-rings. This file proves the bijection on
hom-sets of that adjunction: for a perfect $`\delta`-ring $`P`, composing with
{name}`RingHom.IterateColimit.of` is a bijection from $`\delta`-maps
$`\operatorname{colim}_{\varphi} A \to P` to $`\delta`-maps $`A \to P`
({forward}`TauCeti.DeltaRing.ColimPerfection.lift`). The inverse sends $`g` to
$`\operatorname{mk}(n, x) \mapsto \varphi^{-n}(g(x))`. Naturality of this bijection in $`A` and $`P`
is not stated here. The right adjoint $`\lim_{\varphi}` is
{name (scope := "TauCeti.RingTheory.DeltaRing.Perfection")}`TauCeti.DeltaRing.limPerfection`.

## Main definitions

* {forward}`TauCeti.DeltaRing.ColimPerfection` of $`p` and $`A`: the direct perfection
  $`\operatorname{colim}_{\varphi} A`, with its $`\delta`-structure
  {forward}`TauCeti.DeltaRing.ColimPerfection.instDeltaRing`.
* {forward}`TauCeti.DeltaRing.ColimPerfection.lift`: the hom-set bijection of the adjunction.
* {forward}`TauCeti.DeltaRing.ColimPerfection.ofEquiv`: for perfect $`A`, the canonical map is an
  isomorphism $`A \simeq_{+*} \operatorname{colim}_{\varphi} A`.

## Main results

* {forward}`TauCeti.DeltaRing.ColimPerfection.isDeltaMap_mk`: the stage maps are $`\delta`-maps.
* {forward}`TauCeti.DeltaRing.ColimPerfection.frobenius_eq_ringEquiv`: the Frobenius lift is the
  automorphism induced by $`\varphi`.
* {forward}`TauCeti.DeltaRing.ColimPerfection.isPerfect`: $`\operatorname{colim}_{\varphi} A` is
  perfect.
* {forward}`TauCeti.DeltaRing.ColimPerfection.frobeniusEquiv_symm_mk`: the inverse of its Frobenius
  lift is the shift $`mk n x \mapsto mk (n + 1) x`.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Definition 2.26 and Remark 2.27.
-/

public section

namespace TauCeti.DeltaRing

open RingHom (IterateColimit)
open RingHom.IterateColimit

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

/-- The *direct perfection* $`\operatorname{colim}_{\varphi} A` of a $`\delta`-ring: the direct
limit of $`A \to A \to A \to \cdots` along the Frobenius lift $`\varphi`, the iterate colimit of
{lean}`frobenius p A`. It is an abbreviation so that it inherits the ring structure and the API of
{name}`RingHom.IterateColimit`. -/
abbrev ColimPerfection : Type _ :=
  (frobenius p A).IterateColimit

namespace ColimPerfection

variable {p A}

/-- The stagewise $`\delta` on $`\operatorname{colim}_{\varphi} A`,
$`\operatorname{mk}(n, x) \mapsto \operatorname{mk}(n, \delta(x))`; well defined since $`\varphi`
commutes with $`\delta`. -/
noncomputable def deltaAux : ColimPerfection p A → ColimPerfection p A :=
  DirectLimit.map (transition (frobenius p A)) (transition (frobenius p A)) (fun _ ↦ delta p)
    fun i j h x ↦ by
      rw [transition_apply, transition_apply]
      exact ((Function.Commute.iterate_right (f := delta p) (g := frobenius p A)
        delta_frobenius _).eq x).symm

/-- {name}`deltaAux` is stagewise. -/
private theorem deltaAux_mk (n : ℕ) (x : A) :
    deltaAux (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) n (delta p x) := by
  rw [mk_def, mk_def, deltaAux, DirectLimit.map_def]

variable (p A) in
/-- The $`\delta`-structure on $`\operatorname{colim}_{\varphi} A`, applying $`\delta` in each
stage. -/
noncomputable instance instDeltaRing : DeltaRing p (ColimPerfection p A) where
  delta := deltaAux
  delta_zero := by
    rw [← map_zero (IterateColimit.mk (frobenius p A) 0), deltaAux_mk, delta_zero, map_zero]
  delta_one := by
    rw [← map_one (IterateColimit.mk (frobenius p A) 0), deltaAux_mk, delta_one, map_zero]
  delta_add z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ z w
    rw [← map_add, deltaAux_mk, deltaAux_mk, deltaAux_mk, delta_add, map_add, map_add,
      map_addCorrection]
  delta_mul z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ z w
    rw [← map_mul, deltaAux_mk, deltaAux_mk, deltaAux_mk, delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]

/-- $`\delta` on $`\operatorname{colim}_{\varphi} A` is stagewise. -/
@[simp]
theorem delta_mk (n : ℕ) (x : A) :
    delta p (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) n (delta p x) :=
  deltaAux_mk n x

/-- $`\delta` on $`\operatorname{colim}_{\varphi} A` commutes with the canonical map. -/
@[simp]
theorem delta_of (x : A) : delta p (of (frobenius p A) x) = of (frobenius p A) (delta p x) := by
  rw [← mk_zero, delta_mk]

variable (p A) in
/-- *The stage maps $`A \to \operatorname{colim}_{\varphi} A` are $`\delta`-maps.* -/
theorem isDeltaMap_mk (n : ℕ) : IsDeltaMap p (IterateColimit.mk (frobenius p A) n) :=
  ⟨fun x ↦ (delta_mk n x).symm⟩

variable (p A) in
/-- *The canonical map $`A \to \operatorname{colim}_{\varphi} A` is a $`\delta`-map.* -/
theorem isDeltaMap_of : IsDeltaMap p (of (frobenius p A)) :=
  ⟨fun x ↦ (delta_of x).symm⟩

/-- The Frobenius lift of $`\operatorname{colim}_{\varphi} A` is stagewise. -/
@[simp]
theorem frobenius_mk (n : ℕ) (x : A) :
    frobenius p (ColimPerfection p A) (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) n (frobenius p A x) :=
  ((isDeltaMap_mk p A n).map_frobenius x).symm

/-- The Frobenius lift of $`\operatorname{colim}_{\varphi} A` commutes with the canonical map. -/
@[simp]
theorem frobenius_of (x : A) :
    frobenius p (ColimPerfection p A) (of (frobenius p A) x) =
      of (frobenius p A) (frobenius p A x) :=
  ((isDeltaMap_of p A).map_frobenius x).symm

variable (p A) in
/-- The Frobenius lift of $`\operatorname{colim}_{\varphi} A` is the automorphism
{name}`RingHom.IterateColimit.ringEquiv` induced by the Frobenius lift of {lean}`A`. -/
theorem frobenius_eq_ringEquiv :
    frobenius p (ColimPerfection p A) = (ringEquiv (frobenius p A) : _ →+* _) := by
  ext n x
  simp

variable (p A) in
/-- *$`\operatorname{colim}_{\varphi} A` is a perfect $`\delta`-ring*: its Frobenius lift is
bijective, with inverse the shift $`mk n x \mapsto mk (n + 1) x`. -/
theorem isPerfect : IsPerfect p (ColimPerfection p A) := by
  rw [isPerfect_iff, frobenius_eq_ringEquiv]
  exact (ringEquiv (frobenius p A)).bijective

/-- The inverse of the Frobenius lift of $`\operatorname{colim}_{\varphi} A` is the shift
$`mk n x \mapsto mk (n + 1) x`. -/
@[simp]
theorem frobeniusEquiv_symm_mk (n : ℕ) (x : A) :
    (isPerfect p A).frobeniusEquiv.symm (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) (n + 1) x := by
  rw [RingEquiv.symm_apply_eq, IsPerfect.frobeniusEquiv_apply, frobenius_eq_ringEquiv,
    RingHom.coe_coe, ← ringEquiv_symm_mk, RingEquiv.apply_symm_apply]

/-- The inverse of the Frobenius lift of $`\operatorname{colim}_{\varphi} A` sends
$`\operatorname{of}(x)` to $`\operatorname{mk}(1, x)`. -/
@[simp]
theorem frobeniusEquiv_symm_of (x : A) :
    (isPerfect p A).frobeniusEquiv.symm (of (frobenius p A) x) =
      IterateColimit.mk (frobenius p A) 1 x := by
  rw [← mk_zero, frobeniusEquiv_symm_mk]

section Lift

variable {P : Type*} [CommRing P] [DeltaRing p P] (hP : IsPerfect p P)

/-- $`\varphi^{-n}` undoes $`\varphi^n` in a perfect $`\delta`-ring. -/
private theorem iterate_frobeniusEquiv_symm_iterate_frobenius (n : ℕ) (y : P) :
    hP.frobeniusEquiv.symm^[n] ((frobenius p P)^[n] y) = y :=
  Function.LeftInverse.iterate (hP.frobeniusEquiv_symm_frobenius) n y

/-- The ring homomorphism $`\operatorname{mk}(n, x) \mapsto \varphi^{-n}(g(x))` out of
$`\operatorname{colim}_{\varphi} A`, for a $`\delta`-map $`g : A \to P` into a perfect
$`\delta`-ring. -/
private noncomputable def liftRingHom (g : A →+* P) (hg : IsDeltaMap p g) :
    ColimPerfection p A →+* P :=
  RingHom.IterateColimit.lift (frobenius p A)
    (fun n ↦ ((hP.frobeniusEquiv.symm : P →+* P) ^ n).comp g) fun n x ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe,
        Function.iterate_succ_apply, hg.map_frobenius, IsPerfect.frobeniusEquiv_symm_frobenius]

private theorem liftRingHom_mk (g : A →+* P) (hg : IsDeltaMap p g) (n : ℕ) (x : A) :
    liftRingHom hP g hg (IterateColimit.mk (frobenius p A) n x) =
      hP.frobeniusEquiv.symm^[n] (g x) := by
  refine (lift_mk _ _ n x).trans ?_
  rw [RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe]

private theorem isDeltaMap_liftRingHom (g : A →+* P) (hg : IsDeltaMap p g) :
    IsDeltaMap p (liftRingHom hP g hg) := ⟨fun z ↦ by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  rw [delta_mk, liftRingHom_mk, liftRingHom_mk, hg.map_delta,
    Function.Commute.iterate_right (f := delta p) hP.delta_frobeniusEquiv_symm n]⟩

/-- A $`\delta`-map $`f : \operatorname{colim}_{\varphi} A \to P` into a perfect $`\delta`-ring is
determined by its restriction to the zeroth stage:
$`f(\operatorname{mk}(n, x)) = \varphi^{-n}(f(\operatorname{of}(x)))`. -/
theorem apply_mk_eq {f : ColimPerfection p A →+* P} (hf : IsDeltaMap p f) (n : ℕ)
    (x : A) : f (IterateColimit.mk (frobenius p A) n x) =
      hP.frobeniusEquiv.symm^[n] (f (of (frobenius p A) x)) := by
  rw [of_eq_mk n x,
    (Function.Semiconj.iterate_right (f := IterateColimit.mk (frobenius p A) n)
      (fun y ↦ (frobenius_mk n y).symm) n).eq x,
    (Function.Semiconj.iterate_right hf.map_frobenius n).eq,
    iterate_frobeniusEquiv_symm_iterate_frobenius]

variable (p A) in
/-- *The hom-set bijection of the adjunction between $`\operatorname{colim}_{\varphi}` and the
inclusion of perfect $`\delta`-rings*: for a perfect $`\delta`-ring {lean}`P`, $`\delta`-maps
$`A \to P` correspond to $`\delta`-maps $`\operatorname{colim}_{\varphi} A \to P`, by composing with
the canonical map {name}`RingHom.IterateColimit.of` (Bhatt and Scholze, _Prisms and prismatic
cohomology_, Remark 2.27). Naturality in {lean}`A` and {lean}`P` is not stated here. -/
noncomputable def lift :
    {g : A →+* P // IsDeltaMap p g} ≃ {f : ColimPerfection p A →+* P // IsDeltaMap p f} where
  toFun g := ⟨liftRingHom hP g.val g.property, isDeltaMap_liftRingHom hP g.val g.property⟩
  invFun f := ⟨f.val.comp (of (frobenius p A)),
    f.property.comp (isDeltaMap_of p A)⟩
  left_inv g := Subtype.ext (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, ← mk_zero, liftRingHom_mk, Function.iterate_zero_apply])
  right_inv f := Subtype.ext (hom_ext fun n ↦ RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, liftRingHom_mk, apply_mk_eq hP f.property n x,
      RingHom.comp_apply])

/-- The $`\delta`-map $`\operatorname{colim}_{\varphi} A \to P` attached to {lean}`g` sends
$`\operatorname{mk}(n, x)` to $`\varphi^{-n}(g(x))`. -/
@[simp]
theorem lift_apply_mk (g : {g : A →+* P // IsDeltaMap p g}) (n : ℕ) (x : A) :
    (lift p A hP g).val (IterateColimit.mk (frobenius p A) n x) =
      hP.frobeniusEquiv.symm^[n] (g.val x) :=
  liftRingHom_mk hP g.val g.property n x

/-- The $`\delta`-map $`\operatorname{colim}_{\varphi} A \to P` attached to {lean}`g` extends
{lean}`g` along the canonical map. -/
@[simp]
theorem lift_apply_of (g : {g : A →+* P // IsDeltaMap p g}) (x : A) :
    (lift p A hP g).val (of (frobenius p A) x) = g.val x := by
  rw [← mk_zero, lift_apply_mk, Function.iterate_zero_apply]

/-- The $`\delta`-map $`A \to P` attached to $`f : \operatorname{colim}_{\varphi} A \to P` is its
restriction along the canonical map. -/
@[simp]
theorem lift_symm_apply (f : {f : ColimPerfection p A →+* P // IsDeltaMap p f}) (x : A) :
    ((lift p A hP).symm f).val x = f.val (of (frobenius p A) x) :=
  (rfl)

end Lift

section Perfect

variable (hA : IsPerfect p A)

/-- *For a perfect $`\delta`-ring {lean}`A`, the canonical map is an isomorphism
$`A \simeq_{+*} \operatorname{colim}_{\varphi} A`*: the unit of the adjunction is an isomorphism on
perfect $`\delta`-rings. -/
noncomputable def ofEquiv : A ≃+* ColimPerfection p A :=
  RingEquiv.ofBijective (of (frobenius p A)) (of_bijective_iff.2 hA.bijective)

/-- {name}`ofEquiv` is the canonical map. -/
@[simp]
theorem ofEquiv_apply (x : A) : ofEquiv hA x = of (frobenius p A) x :=
  (rfl)

/-- The inverse of {name}`ofEquiv` sends $`\operatorname{mk}(n, x)` to $`\varphi^{-n} x`. -/
@[simp]
theorem ofEquiv_symm_mk (n : ℕ) (x : A) :
    (ofEquiv hA).symm (IterateColimit.mk (frobenius p A) n x) = hA.frobeniusEquiv.symm^[n] x := by
  rw [RingEquiv.symm_apply_eq, ofEquiv_apply, of_eq_mk n,
    Function.RightInverse.iterate hA.frobenius_frobeniusEquiv_symm n x]

/-- The inverse of {name}`ofEquiv` is a left inverse of the canonical map. -/
@[simp]
theorem ofEquiv_symm_of (x : A) : (ofEquiv hA).symm (of (frobenius p A) x) = x := by
  rw [RingEquiv.symm_apply_eq, ofEquiv_apply]

end Perfect

end ColimPerfection

end TauCeti.DeltaRing
