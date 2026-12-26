/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RepresentationTheory.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Compressing central endomorphisms along a retraction

Let $`p : \rho \to \sigma` be an intertwining map of representations with a section
$`s : \sigma \to \rho`, that is $`p \circ s = 1`, so that $`\sigma` is a retract of $`\rho`. A
central element $`c` of the algebra $`\operatorname{End}_G(\rho)` of intertwining endomorphisms of
$`\rho` compresses to $`p \circ c \circ s`, which is central in $`\operatorname{End}_G(\sigma)`.
This compression is an $`A`-algebra homomorphism
$`Z(\operatorname{End}_G(\rho)) \to Z(\operatorname{End}_G(\sigma))`
({forward}`Representation.IntertwiningMap.centerCompress`).

The compression $`d` of $`c` is characterized by $`d \circ p = p \circ c`
({forward}`Representation.IntertwiningMap.centerCompress_eq_iff`), so it does not depend on the
section. More generally $`d` and $`c` are intertwined by every intertwining map between $`\rho` and
$`\sigma`, in either direction ({forward}`Representation.IntertwiningMap.centerCompress_comp` and
{forward}`Representation.IntertwiningMap.comp_centerCompress`): every map $`\chi : \rho \to \sigma`
factors as $`p \circ (s \circ \chi)` through the endomorphism $`s \circ \chi` of $`\rho`, which
commutes with $`c`.

For the permutation representations $`A[G / K']` and $`A[G / K]` of a group $`G` and subgroups
$`K' \le K` of finite index invertible in $`A`, the projection on cosets with the normalized
transfer as its section makes $`A[G / K]` a retract of $`A[G / K']`. The compression is then the
transition map between the centres of the Hecke algebras $`\operatorname{End}_G(A[G / K'])` and
$`\operatorname{End}_G(A[G / K])` along which the Bernstein centre of a locally profinite group is
the inverse limit.

## Main definitions

* {forward}`Representation.IntertwiningMap.centerCompress` applied to $`p`, $`s` and $`h`: for
  $`h : p \circ s = 1`, the $`A`-algebra homomorphism $`c \mapsto p \circ c \circ s` from the centre
  of $`\operatorname{End}_G(\rho)` to the centre of $`\operatorname{End}_G(\sigma)`.

## Main results

* {forward}`Representation.IntertwiningMap.centerCompress_comp`,
  {forward}`Representation.IntertwiningMap.comp_centerCompress`: intertwining maps
  $`\rho \to \sigma` and $`\sigma \to \rho` intertwine a central element with its compression.
* {forward}`Representation.IntertwiningMap.centerCompress_eq_iff`: the compression of $`c` is the
  central element $`d` with $`d \circ p = p \circ c`.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8.
-/

public section

namespace Representation.IntertwiningMap

/-- Equivariant endomorphisms form a ring under composition and pointwise addition. -/
instance instRing {A G V : Type*} [CommSemiring A] [Monoid G] [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) : Ring (IntertwiningMap ρ ρ) where

variable {A G V W : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}

/-- A central intertwining endomorphism commutes with every intertwining endomorphism, pointwise. -/
private theorem apply_apply_comm {c : IntertwiningMap ρ ρ}
    (hc : c ∈ Subalgebra.center A (IntertwiningMap ρ ρ)) (b : IntertwiningMap ρ ρ) (v : V) :
    b (c v) = c (b v) := by
  simpa using congr($(Subalgebra.mem_center_iff.1 hc b) v)

/-- A section {lean}`s` of {lean}`p` is a right inverse of {lean}`p` pointwise: {lean}`p (s w) = w`.
-/
private theorem apply_apply_of_comp_eq_id {p : IntertwiningMap ρ σ} {s : IntertwiningMap σ ρ}
    (h : p.comp s = id σ) (w : W) : p (s w) = w := by
  simpa using congr($h w)

/-- The compression $`p \circ c \circ s` of a central endomorphism {lean}`c` intertwines {lean}`c`
with itself along every intertwining map $`\chi : \rho \to \sigma`. The underlying statement of
{forward}`centerCompress_comp`. -/
private theorem compress_comp {p : IntertwiningMap ρ σ} {s : IntertwiningMap σ ρ}
    (h : p.comp s = id σ) {c : IntertwiningMap ρ ρ}
    (hc : c ∈ Subalgebra.center A (IntertwiningMap ρ ρ)) (χ : IntertwiningMap ρ σ) :
    (p.comp (c.comp s)).comp χ = χ.comp c := by
  ext v
  -- `χ = p ∘ (s ∘ χ)`, and the endomorphism `s ∘ χ` of `ρ` commutes with `c`.
  have := apply_apply_comm hc (s.comp χ) v
  simp only [comp_apply] at this
  simp only [toLinearMap_apply, comp_apply]
  rw [← this, apply_apply_of_comp_eq_id h]

/-- The compression $`p \circ c \circ s` of a central endomorphism {lean}`c` of {lean}`ρ` is central
in $`\operatorname{End}_G(\sigma)`. -/
private theorem compress_mem_center {p : IntertwiningMap ρ σ} {s : IntertwiningMap σ ρ}
    (h : p.comp s = id σ) {c : IntertwiningMap ρ ρ}
    (hc : c ∈ Subalgebra.center A (IntertwiningMap ρ ρ)) :
    p.comp (c.comp s) ∈ Subalgebra.center A (IntertwiningMap σ σ) := by
  refine Subalgebra.mem_center_iff.2 fun b ↦ IntertwiningMap.ext <| LinearMap.ext fun w ↦ ?_
  -- Write `b = (b ∘ p) ∘ s` and move `b ∘ p : ρ → σ` across the compression.
  have := congr($(compress_comp h hc (b.comp p)) (s w))
  simp only [comp_apply, apply_apply_of_comp_eq_id h] at this
  simp only [toLinearMap_apply, mul_apply, comp_apply]
  exact this.symm

variable (p : IntertwiningMap ρ σ) (s : IntertwiningMap σ ρ) (h : p.comp s = id σ)

/-- *Compression of central endomorphisms along a retraction.* For intertwining maps
$`p : \rho \to \sigma` and $`s : \sigma \to \rho` with $`p \circ s = 1`, the {lean}`A`-algebra
homomorphism $`c \mapsto p \circ c \circ s` from the centre of $`\operatorname{End}_G(\rho)` to the
centre of $`\operatorname{End}_G(\sigma)`. -/
def centerCompress :
    Subalgebra.center A (IntertwiningMap ρ ρ) →ₐ[A] Subalgebra.center A (IntertwiningMap σ σ) where
  toFun c := ⟨p.comp ((c : IntertwiningMap ρ ρ).comp s), compress_mem_center h c.property⟩
  map_one' := Subtype.ext h
  map_mul' c d := Subtype.ext <| by
    have := compress_comp h c.property p
    ext w
    simpa using congr($this ((d : IntertwiningMap ρ ρ) (s w))).symm
  map_zero' := Subtype.ext <| by ext; simp
  map_add' c d := Subtype.ext <| by ext; simp
  commutes' a := Subtype.ext <| by
    ext w
    simpa using congr(a • $h w)

/-- The compression of {lean}`c` is $`p \circ c \circ s`. -/
@[simp]
theorem coe_centerCompress (c : Subalgebra.center A (IntertwiningMap ρ ρ)) :
    (centerCompress p s h c : IntertwiningMap σ σ) = p.comp ((c : IntertwiningMap ρ ρ).comp s) :=
  (rfl)

/-- *Intertwining maps $`\rho \to \sigma` intertwine a central element with its compression*:
$`d \circ \chi = \chi \circ c` for the compression $`d` of {lean}`c` and every intertwining map
$`\chi : \rho \to \sigma`. -/
theorem centerCompress_comp (c : Subalgebra.center A (IntertwiningMap ρ ρ))
    (χ : IntertwiningMap ρ σ) :
    (centerCompress p s h c : IntertwiningMap σ σ).comp χ = χ.comp c :=
  compress_comp h c.property χ

/-- *Intertwining maps $`\sigma \to \rho` intertwine a central element with its compression*:
$`\psi \circ d = c \circ \psi` for the compression $`d` of {lean}`c` and every intertwining map
$`\psi : \sigma \to \rho`. -/
theorem comp_centerCompress (c : Subalgebra.center A (IntertwiningMap ρ ρ))
    (ψ : IntertwiningMap σ ρ) :
    ψ.comp (centerCompress p s h c : IntertwiningMap σ σ) = (c : IntertwiningMap ρ ρ).comp ψ := by
  ext w
  -- `ψ ∘ p` is an endomorphism of `ρ`, so it commutes with `c`.
  have := apply_apply_comm c.property (ψ.comp p) (s w)
  simp only [comp_apply, apply_apply_of_comp_eq_id h] at this
  simpa using this

/-- *The compression is characterized by the retraction*: the compression of {lean}`c` is the
central element {lean}`d` with $`d \circ p = p \circ c`. In particular it does not depend on the
section {lean}`s`. -/
theorem centerCompress_eq_iff {c : Subalgebra.center A (IntertwiningMap ρ ρ)}
    {d : Subalgebra.center A (IntertwiningMap σ σ)} :
    centerCompress p s h c = d ↔
      (d : IntertwiningMap σ σ).comp p = p.comp (c : IntertwiningMap ρ ρ) := by
  refine ⟨fun hd ↦ hd ▸ centerCompress_comp p s h c p, fun hd ↦ Subtype.ext ?_⟩
  ext w
  simpa [apply_apply_of_comp_eq_id h] using congr($hd (s w)).symm

end Representation.IntertwiningMap
