/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Dwork
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Frobenius
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite Fontaine maps $`\theta_r : W(R^\flat) \to W_r(R)`

Let $`R` be a $`p`-adically complete ring in which $`p` is not a unit, with tilt $`R^\flat` =
{name}`PreTilt` $`R` $`p`, sharp map $`x \mapsto x^\sharp` and Fontaine's map
$`\theta : W(R^\flat) \to R` (Mathlib's {name}`WittVector.fontaineTheta`). For every length $`r`
there is a ring homomorphism

  $`\theta_r : W(R^\flat) \to W_r(R)`

({forward}`TauCeti.WittVector.finiteFontaineTheta` applied to $`R`, $`p` and $`r`) into the Witt
vectors of length $`r` of $`R`, with

* $`\theta_r([a]) = [a^\sharp]` on Teichmüller representatives
  ({forward (full := TauCeti.WittVector.finiteFontaineTheta_teichmuller)}`finiteFontaineTheta_teichmuller`);
* $`\operatorname{res} \circ \theta_s = \theta_r` for the restriction
  $`\operatorname{res} : W_s(R) \to W_r(R)`, $`r \le s`
  ({forward (full := TauCeti.WittVector.truncate_finiteFontaineTheta)}`truncate_finiteFontaineTheta`);
* $`F \circ \theta_{r+1} = \theta_r \circ \varphi` for the length-reducing Witt Frobenius
  $`F : W_{r+1}(R) \to W_r(R)` and the Witt vector Frobenius $`\varphi` of $`W(R^\flat)`
  ({forward (full := TauCeti.WittVector.frobenius_finiteFontaineTheta)}`frobenius_finiteFontaineTheta`);
* the zeroth coordinate of $`\theta_{r+1}` is $`\theta`
  ({forward (full := TauCeti.WittVector.coeff_zero_finiteFontaineTheta)}`coeff_zero_finiteFontaineTheta`),
  so that $`\theta_1` is Fontaine's map; and
* the $`i`-th ghost component of $`\theta_r` is $`\theta \circ \varphi^i`
  ({forward (full := TauCeti.WittVector.ghostComponent_finiteFontaineTheta)}`ghostComponent_finiteFontaineTheta`).

At length zero the target is the zero ring. The maps are natural in $`R`
({forward (full := TauCeti.WittVector.map_finiteFontaineTheta)}`map_finiteFontaineTheta`). These are
the maps $`\theta_r` of Bhatt–Morrow–Scholze, normalised by $`\theta_r([a]) = [a^\sharp]`; their
Frobenius-shifted companion maps $`\theta_r \circ \varphi^{-r}`, with kernels
$`\varphi^r(\ker \theta_r)`, instead send $`[a]` to the Teichmüller representative of the sharp of
$`a^{1 / p^r}`.

## Construction

$`W(R^\flat)` has no $`p`-torsion and its Witt vector Frobenius $`\varphi` lifts the $`p`-th power
map modulo $`p`, so Dwork's criterion gives the coefficient diagonal
$`s : W(R^\flat) \to W(W(R^\flat))`, the ring homomorphism whose $`i`-th ghost component is
$`\varphi^i` ({name}`TauCeti.WittVector.dworkLift`). Then $`\theta_r` is the truncation to length
$`r` of $`W(\theta) \circ s : W(R^\flat) \to W(R)`
({forward (full := TauCeti.WittVector.finiteFontaineTheta_def)}`finiteFontaineTheta_def`). As ghost
components commute with $`W(\theta)`, the $`i`-th ghost component of $`\theta_r` is
$`\theta \circ \varphi^i`. The Teichmüller formula holds because $`s([a]) = [[a]]`, both having
ghost components $`[a]^{p^i}`; the Frobenius formula because $`F \circ s = s \circ \varphi`, both
having ghost components $`\varphi^{i + 1}`.

## Main definitions

* {forward}`TauCeti.WittVector.finiteFontaineTheta`: the finite Fontaine map
  $`\theta_r : W(R^\flat) \to W_r(R)`.

## Main results

* {forward}`TauCeti.WittVector.finiteFontaineTheta_def`,
  {forward}`TauCeti.WittVector.finiteFontaineTheta_apply`: $`\theta_r` is the truncation of
  $`W(\theta) \circ s`.
* {forward}`TauCeti.WittVector.finiteFontaineTheta_teichmuller`: $`\theta_r([a]) = [a^\sharp]`.
* {forward}`TauCeti.WittVector.truncate_finiteFontaineTheta`: restriction of $`\theta_s` to length
  $`r` is $`\theta_r`.
* {forward}`TauCeti.WittVector.frobenius_finiteFontaineTheta`:
  $`F(\theta_{r+1}(x)) = \theta_r(\varphi(x))`.
* {forward}`TauCeti.WittVector.coeff_zero_finiteFontaineTheta`: the zeroth coordinate of
  $`\theta_{r+1}` is $`\theta`.
* {forward}`TauCeti.WittVector.ghostComponent_finiteFontaineTheta`: the ghost components of
  $`\theta_r` are the maps $`\theta \circ \varphi^i`.
* {forward}`TauCeti.WittVector.map_finiteFontaineTheta`: naturality of $`\theta_r` in $`R`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  Lemma 3.2 and the discussion following it.
* L. Fargues, J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  §1.2.1, Lemma 1.2.3, for the coefficient diagonal built from a Frobenius lift.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.WittVector

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

local notation "R♭" => PreTilt R p
local notation "𝕎" => _root_.WittVector p

/-- *The finite Fontaine map* $`\theta_r : W(R^\flat) \to W_r(R)` into the Witt vectors of length
{lean}`r`. It sends a Teichmüller representative $`[a]` to $`[a^\sharp]`, its zeroth coordinate is
Fontaine's map $`\theta`, and its $`i`-th ghost component is $`\theta \circ \varphi^i`; the maps for
varying {lean}`r` are compatible with restriction, and the length-reducing Witt Frobenius
intertwines $`\theta_{r+1}` with $`\theta_r \circ \varphi`. It is the truncation of
$`W(\theta) \circ s`, where $`s : W(R^\flat) \to W(W(R^\flat))` is the Dwork lift of the Witt vector
Frobenius $`\varphi` of $`W(R^\flat)`. -/
noncomputable def finiteFontaineTheta (r : ℕ) : 𝕎 R♭ →+* TruncatedWittVector p r R :=
  ((truncate r).comp (map (fontaineTheta R p))).comp
    (dworkLift p_mem_nonZeroDivisors frobenius (isFrobeniusLift_frobenius p R♭).dvd_sub_pow)

variable {R p}

/-- The defining formula of $`\theta_r`: the truncation of $`W(\theta) \circ s`, where $`s` is the
Dwork lift of the Witt vector Frobenius of $`W(R^\flat)`. -/
theorem finiteFontaineTheta_def (r : ℕ) :
    finiteFontaineTheta R p r = ((truncate r).comp (map (fontaineTheta R p))).comp
      (dworkLift p_mem_nonZeroDivisors frobenius (isFrobeniusLift_frobenius p R♭).dvd_sub_pow) :=
  (rfl)

/-- The defining formula of $`\theta_r`, elementwise: $`\theta_r x` is the truncation of
$`W(\theta) (s x)`. -/
theorem finiteFontaineTheta_apply (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineTheta R p r x = truncate r (map (fontaineTheta R p)
      (dworkLift p_mem_nonZeroDivisors frobenius (isFrobeniusLift_frobenius p R♭).dvd_sub_pow
        x)) :=
  (rfl)

/-- *The ghost components of $`\theta_r`*: the {lean}`i`-th ghost component of $`\theta_r x` is
$`\theta(\varphi^i(x))`. -/
@[simp]
theorem ghostComponent_finiteFontaineTheta {r : ℕ} (i : Fin r) (x : 𝕎 R♭) :
    TruncatedWittVector.ghostComponent i (finiteFontaineTheta R p r x) =
      fontaineTheta R p (frobenius^[i] x) := by
  rw [finiteFontaineTheta_apply, TruncatedWittVector.ghostComponent_wittVector_truncate,
    ghostComponent_map, ghostComponent_dworkLift]

/-- *$`\theta_r` on Teichmüller representatives*: $`\theta_r([a]) = [a^\sharp]`. -/
@[simp]
theorem finiteFontaineTheta_teichmuller (r : ℕ) (a : R♭) :
    finiteFontaineTheta R p r (teichmuller p a) = TruncatedWittVector.teichmuller p r a.untilt := by
  rw [finiteFontaineTheta_apply, dworkLift_eq_teichmuller _ _ _ (frobenius_teichmuller a),
    map_teichmuller, fontaineTheta_teichmuller,
    TruncatedWittVector.wittVector_truncate_teichmuller]

/-- *$`\theta_r` is compatible with restriction*: for $`r \le s`, restricting $`\theta_s x` to
length {lean}`r` gives $`\theta_r x`. -/
@[simp]
theorem truncate_finiteFontaineTheta {r s : ℕ} (h : r ≤ s) (x : 𝕎 R♭) :
    TruncatedWittVector.truncate h (finiteFontaineTheta R p s x) = finiteFontaineTheta R p r x := by
  rw [finiteFontaineTheta_apply, finiteFontaineTheta_apply,
    TruncatedWittVector.truncate_wittVector_truncate]

/-- *$`\theta_r` is compatible with restriction*, as ring homomorphisms. -/
theorem truncate_comp_finiteFontaineTheta {r s : ℕ} (h : r ≤ s) :
    (TruncatedWittVector.truncate h).comp (finiteFontaineTheta R p s) =
      finiteFontaineTheta R p r :=
  RingHom.ext (truncate_finiteFontaineTheta h)

/-- *$`\theta_r` intertwines the Frobenius maps*: the length-reducing Witt Frobenius
$`F : W_{r+1}(R) \to W_r(R)` satisfies $`F(\theta_{r+1}(x)) = \theta_r(\varphi(x))`. -/
@[simp]
theorem frobenius_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.frobenius r (finiteFontaineTheta R p (r + 1) x) =
      finiteFontaineTheta R p r (frobenius x) := by
  rw [finiteFontaineTheta_apply, finiteFontaineTheta_apply,
    TruncatedWittVector.frobenius_wittVector_truncate, ← WittVector.map_frobenius,
    frobenius_dworkLift]

/-- *$`\theta_r` intertwines the Frobenius maps*, as ring homomorphisms:
$`F \circ \theta_{r+1} = \theta_r \circ \varphi`. -/
theorem frobenius_comp_finiteFontaineTheta (r : ℕ) :
    (TruncatedWittVector.frobenius r).comp (finiteFontaineTheta R p (r + 1)) =
      (finiteFontaineTheta R p r).comp frobenius :=
  RingHom.ext (frobenius_finiteFontaineTheta r)

/-- *The zeroth coordinate of $`\theta_{r+1}` is Fontaine's map*; in particular $`\theta_1` is
$`\theta`. -/
@[simp]
theorem coeff_zero_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineTheta R p (r + 1) x).coeff 0 = fontaineTheta R p x := by
  rw [finiteFontaineTheta_apply, coeff_truncate, Fin.val_zero, map_coeff, coeff_zero_dworkLift]

/-- *Naturality of $`\theta_r`*: for a ring homomorphism {lean}`f : R →+* S` of {lean}`p`-adically
complete rings, $`W_r(f)(\theta_r(x)) = \theta_r(W(f^\flat)(x))`, where $`f^\flat` =
{lean}`PreTilt.map p f`. -/
theorem map_finiteFontaineTheta {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S] (f : R →+* S) (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.map r f (finiteFontaineTheta R p r x) =
      finiteFontaineTheta S p r (map (PreTilt.map p f) x) := by
  rw [finiteFontaineTheta_apply, finiteFontaineTheta_apply,
    TruncatedWittVector.map_wittVector_truncate,
    ← map_dworkLift p_mem_nonZeroDivisors _ (isFrobeniusLift_frobenius p R♭).dvd_sub_pow _ _ _ _
      fun y ↦ WittVector.map_frobenius _ y]
  congr 1
  ext n
  simp only [map_coeff, theta_natural]

end TauCeti.WittVector
