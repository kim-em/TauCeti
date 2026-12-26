/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.MvPolynomial.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing below the depth, axiomatically

Let $`A` be a commutative ring and $`M \mapsto H^n(M)` a family of maps from $`A`-modules to
$`A`-modules, indexed by $`n : \mathbb{N}`, with two properties:

* _torsion_: every element of every $`H^n(N)` is killed by a power of each element $`r` of some
  ideal $`I` (or of a given sequence);
* _regularity_: if $`r` is regular on $`N` and $`H^m(N / r N) = 0` for every $`m < n`, then $`r` is
  regular on $`H^n(N)`.

Then $`H^n(M) = 0` as soon as $`I` contains a weakly $`M`-regular sequence of length greater than
$`n`. The proof is an induction on $`n` that uses the elements of the sequence one after the other:
if $`\mathit{rs} = r :: \mathit{rs}'`, then $`\mathit{rs}'` is weakly regular on $`M / r M`, so
$`H^m(M / r M) = 0` for $`m < n` by induction, hence $`r` is regular on $`H^n(M)`; as every element
of $`H^n(M)` is killed by a power of $`r`, $`H^n(M) = 0`.

No functoriality, exactness, finiteness or Noetherian hypothesis is needed. The families $`H` of
interest are the groups $`\operatorname{Ext}^n(A / I, -)` and the local cohomology groups
$`H^n_I(-)` (for the latter, over a Noetherian ring, Tau Ceti has
{name (scope := "TauCeti.RingTheory.Depth.LocalCohomology")}`localCohomology.isZero_obj_of_lt_depth`),
and relative cohomology groups of functors on rings, computed through modules over $`A`, for which
no long exact sequence in the module variable is available a priori. Over a Noetherian ring and for
a finite module, the existence of the regular sequence follows from a bound on the depth
{name}`Ideal.depth`, through {name}`Ideal.exists_isWeaklyRegular_of_le_depth`; this gives the
vanishing below the depth.

## Main results

* {forward}`RingTheory.Sequence.IsWeaklyRegular.subsingleton_of_lt_length`: if $`\mathit{rs}` is
  weakly $`M`-regular and longer than $`n`, and the two properties hold for the elements of
  $`\mathit{rs}`, then $`H^n(M) = 0`.
* {forward}`Ideal.subsingleton_of_isWeaklyRegular`: the same with the properties stated for the
  elements of an ideal $`I` containing the sequence.
* {forward}`Ideal.subsingleton_of_lt_depth`: over a Noetherian ring, $`H^n(M) = 0` for a finite
  module $`M` and every $`n < \operatorname{depth}_I(M)`.
* {forward}`Ideal.subsingleton_of_sub_mem_of_flat_aeval`: under the torsion and regularity
  hypotheses of {forward}`Ideal.subsingleton_of_isWeaklyRegular`, if $`I` contains the coordinate
  differences $`x(\operatorname{castAdd}(d, i)) - x(\operatorname{natAdd}(d, i))` for a flat
  evaluation {name}`MvPolynomial.aeval` $`x`, then $`H^n(A) = 0` for every $`n < d`.

## References

* This result corresponds to the source's depth-vanishing theorem and
  the source's vanishing lemma for weakly regular sequences in the file
  Lib/Cohomology/Hodge/DepthVanishing of the folder grh of https://github.com/lsernau/grh-lean
  at commit 72fead102f663d5c7a407964a13dc0cf9d977207, whose route (induction on $`n`, using the
  elements of the regular sequence one after the other) is followed here. In the statements
  here, the regularity hypothesis is required only for the elements of $`I` (resp. of the
  sequence), not for every element regular on $`N`, and so is the torsion hypothesis in the
  sequence form.
* For the classical case $`H = \operatorname{Ext}(A / I, -)`: H. Matsumura, _Commutative Ring
  Theory_, Theorem 16.6; for local cohomology: [Stacks Project, Lemma
  47.11.1](https://stacks.math.columbia.edu/tag/0AVZ).
* {forward}`Ideal.subsingleton_of_sub_mem_of_flat_aeval` is adapted from the source's theorem on
  Hodge vanishing along the diagonal in src/Lib/Cohomology/Hodge/DepthVanishing.lean of
  https://github.com/lsernau/grh-lean at commit cf8d57980d503952316f62ee86a46790e7d60e8c (Apache
  2.0, Copyright 2026 Anthropic, PBC).
-/

public section

universe w v u

open CategoryTheory

variable {A : Type u} [CommRing A]

namespace RingTheory.Sequence.IsWeaklyRegular

/-- *Depth vanishing*, axiomatic form. Let {lean}`H : ℕ → ModuleCat A → ModuleCat A` be a family of
maps such that, for each element $`r` of a list {lean}`rs`, every element of every $`H^n(N)` is
killed by a power of $`r`, and $`r` is regular on $`H^n(N)` whenever $`r` is regular on $`N` and
$`H^m(N / r N) = 0` for all $`m < n`. If {lean}`rs` is weakly regular on {lean}`M` and has length
greater than {lean}`n`, then $`H^n(M) = 0`. -/
theorem subsingleton_of_lt_length (H : ℕ → ModuleCat.{v} A → ModuleCat.{w} A) {rs : List A}
    (htors : ∀ r ∈ rs, ∀ n N (x : H n N), ∃ k : ℕ, r ^ k • x = 0)
    (hreg : ∀ r ∈ rs, ∀ n (N : ModuleCat.{v} A), IsSMulRegular N r →
      (∀ m < n, Subsingleton (H m (.of A (QuotSMulTop r N)))) → IsSMulRegular (H n N) r)
    {M : ModuleCat.{v} A} (hrs : IsWeaklyRegular M rs) {n : ℕ} (hn : n < rs.length) :
    Subsingleton (H n M) := by
  induction n using Nat.strong_induction_on generalizing M rs with
  | _ n ih =>
  obtain _ | ⟨r, rs⟩ := rs
  · simp at hn
  have hrs' := (isWeaklyRegular_cons_iff M r rs).1 hrs
  -- The tail is weakly regular on `M ⧸ r M`, so the lower groups of `M ⧸ r M` vanish.
  have hlow (m : ℕ) (hm : m < n) : Subsingleton (H m (.of A (QuotSMulTop r M))) :=
    ih m hm (fun s hs ↦ htors s (List.mem_cons_of_mem r hs))
      (fun s hs ↦ hreg s (List.mem_cons_of_mem r hs)) hrs'.2
      (by simp only [List.length_cons] at hn; omega)
  have hr := hreg r List.mem_cons_self n M hrs'.1 hlow
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨k, hk⟩ := htors r List.mem_cons_self n M x
  exact (hr.pow k).right_eq_zero_of_smul hk

end RingTheory.Sequence.IsWeaklyRegular

namespace Ideal

open RingTheory.Sequence

/-- *Depth vanishing.* Let {lean}`I` be an ideal and {lean}`H : ℕ → ModuleCat A → ModuleCat A` a
family of maps such that every element of every $`H^n(N)` is killed by a power of each element of
{lean}`I`, and an element $`r \in I` regular on $`N` is regular on $`H^n(N)` whenever
$`H^m(N / r N) = 0` for all $`m < n`. If {lean}`I` contains a weakly {lean}`M`-regular sequence of
length greater than {lean}`n`, then $`H^n(M) = 0`. -/
theorem subsingleton_of_isWeaklyRegular (I : Ideal A) (H : ℕ → ModuleCat.{v} A → ModuleCat.{w} A)
    (htors : ∀ r ∈ I, ∀ n N (x : H n N), ∃ k : ℕ, r ^ k • x = 0)
    (hreg : ∀ r ∈ I, ∀ n (N : ModuleCat.{v} A), IsSMulRegular N r →
      (∀ m < n, Subsingleton (H m (.of A (QuotSMulTop r N)))) → IsSMulRegular (H n N) r)
    {M : ModuleCat.{v} A} {rs : List A} (hI : ∀ r ∈ rs, r ∈ I) (hrs : IsWeaklyRegular M rs)
    {n : ℕ} (hn : n < rs.length) :
    Subsingleton (H n M) :=
  hrs.subsingleton_of_lt_length H (fun r hr ↦ htors r (hI r hr)) (fun r hr ↦ hreg r (hI r hr)) hn

/-- *Vanishing below the depth.* Let {lean}`M` be a finite module over a Noetherian ring, {lean}`I`
an ideal, and {lean}`H : ℕ → ModuleCat A → ModuleCat A` a family of maps such that every element of
every $`H^n(N)` is killed by a power of each element of {lean}`I`, and an element $`r \in I` regular
on $`N` is regular on $`H^n(N)` whenever $`H^m(N / r N) = 0` for all $`m < n`. Then $`H^n(M) = 0`
for every {lean}`n < I.depth M`; in particular $`H^n(M) = 0` for all {lean}`n` when $`I M = M`. For
a local ring and its maximal ideal, {lean}`I.depth M` is {name}`IsLocalRing.depth` of $`M`. -/
theorem subsingleton_of_lt_depth [IsNoetherianRing A] [Small.{v} A] (I : Ideal A)
    (H : ℕ → ModuleCat.{v} A → ModuleCat.{w} A)
    (htors : ∀ r ∈ I, ∀ n N (x : H n N), ∃ k : ℕ, r ^ k • x = 0)
    (hreg : ∀ r ∈ I, ∀ n (N : ModuleCat.{v} A), IsSMulRegular N r →
      (∀ m < n, Subsingleton (H m (.of A (QuotSMulTop r N)))) → IsSMulRegular (H n N) r)
    (M : ModuleCat.{v} A) [Module.Finite A M] {n : ℕ} (hn : (n : ℕ∞) < I.depth M) :
    Subsingleton (H n M) := by
  obtain ⟨rs, hlen, hI, hrs⟩ := I.exists_isWeaklyRegular_of_le_depth M (n := n + 1)
    (by exact_mod_cast Order.add_one_le_of_lt hn)
  exact I.subsingleton_of_isWeaklyRegular H htors hreg hI hrs (by omega)

/-- *Depth vanishing along flat coordinate differences.* Under the torsion and regularity hypotheses
of {name}`Ideal.subsingleton_of_isWeaklyRegular`, if {lean}`I` contains the coordinate differences
$`x(\operatorname{castAdd}(d, i)) - x(\operatorname{natAdd}(d, i))` for a flat evaluation
{lean}`MvPolynomial (Fin (d + d)) R →ₐ[R] A`, then $`H^n(A) = 0` for all $`n < d`. -/
theorem subsingleton_of_sub_mem_of_flat_aeval {R : Type*} [CommRing R] [Algebra R A]
    (I : Ideal A) (H : ℕ → ModuleCat.{u} A → ModuleCat.{w} A)
    (htors : ∀ r ∈ I, ∀ n N (x : H n N), ∃ k : ℕ, r ^ k • x = 0)
    (hreg : ∀ r ∈ I, ∀ n (N : ModuleCat.{u} A), IsSMulRegular N r →
      (∀ m < n, Subsingleton (H m (.of A (QuotSMulTop r N)))) → IsSMulRegular (H n N) r)
    {d : ℕ} {x : Fin (d + d) → A} (hx : (MvPolynomial.aeval (R := R) x).toRingHom.Flat)
    (h_mem : ∀ i : Fin d, x (Fin.castAdd d i) - x (Fin.natAdd d i) ∈ I)
    {n : ℕ} (hn : n < d) :
    Subsingleton (H n (.of A A)) := by
  refine I.subsingleton_of_isWeaklyRegular H htors hreg ?_
    (MvPolynomial.isWeaklyRegular_ofFn_sub_of_flat (R := R) hx) (by simpa using hn)
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact h_mem i

end Ideal
