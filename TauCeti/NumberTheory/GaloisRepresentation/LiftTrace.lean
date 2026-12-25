/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Character.DiagonalRep
-- Non-public: used only inside proofs.
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
import TauCeti.RepresentationTheory.Semisimple.SemiprimeSpan
import TauCeti.RepresentationTheory.Semisimple.TraceForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Lift traces and block-diagonal lattices

Let $`G` be a group, $`K` a field, $`\chi, \psi` (monoid homomorphisms from $`G` to $`K`)
characters, $`R`, a monoid homomorphism from $`G` to $`M_{\iota}(K)`, a matrix representation and
$`t \in \mathbb{N}`. A representation $`u`, a monoid homomorphism from $`G` to
$`M_{\iota \oplus \operatorname{Fin} t}(K)`, has *lift trace* $`(\psi, R, t)` (relative to $`\chi`)
when it is isomorphic to the direct sum $`(R \otimes \psi) \oplus \bigoplus_{e < t} \chi^e`: some
$`P \in \operatorname{GL}_{\iota \oplus \operatorname{Fin} t}(K)` has
$`u(g) P = P \cdot \operatorname{diag}(\psi(g) R(g), \chi(g)^0, \ldots, \chi(g)^{t-1})` for all
$`g`.

Over a field of characteristic zero, when $`u` and $`R` are semisimple, this holds exactly when
$`tr u(g) = \psi(g) tr R(g) + \sum_{e < t} \chi(g)^e` for all $`g`
({forward}`MonoidHom.hasLiftTrace_iff_trace_eq`). The span of the block representation
$`g \mapsto \operatorname{diag}(\psi(g) R(g), \bigoplus_e \chi(g)^e)` is semiprime: the twist of the
semisimple $`R` by $`\psi` is semisimple, the span of a diagonal representation is semiprime, and a
direct sum of homomorphisms with semiprime span has semiprime span. A semisimple representation with
the traces of a representation with semiprime span is conjugate to it
({name}`MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`).

The integral form: let $`f : O \to K` be a ring homomorphism, $`\psi, \chi` monoid homomorphisms
from $`G` to $`O` and $`R_0`, a monoid homomorphism from $`G` to $`M_{\iota}(O)`, with the matrices
$`\psi(g) R_0(g)` spanning $`M_{\iota}(O)`. A representation $`R'` over $`K` whose trace pairing is
nondegenerate on its span, with $`tr R'(g) = f(\psi(g) tr R_0(g) + \sum_{e < t} \chi(g)^e)`, is
conjugate to the image under $`f` of the block-diagonal representation
$`g \mapsto \operatorname{diag}(\psi(g) R_0(g), \bigoplus_e \chi(g)^e)` over $`O`
({forward}`MonoidHom.exists_mul_eq_mul_map_fromBlocks_of_trace_eq`): it has a block-diagonal
lattice.

## Main definitions

* {forward}`MonoidHom.HasLiftTrace`: $`u` is isomorphic to
  $`(R \otimes \psi) \oplus \bigoplus_{e < t} \chi^e`.

## Main results

* {forward}`MonoidHom.HasLiftTrace.trace_eq`: a representation with lift trace $`(\psi, R, t)` has
  the trace $`\psi \cdot tr R + \sum_{e < t} \chi^e`.
* {forward}`MonoidHom.HasLiftTrace.of_trace_eq` and {forward}`MonoidHom.hasLiftTrace_iff_trace_eq`:
  *in characteristic zero, for semisimple $`u` and $`R`, having lift trace $`(\psi, R, t)` is the
  trace identity.*
* {forward}`MonoidHom.exists_mul_eq_mul_map_fromBlocks_of_trace_eq`: in characteristic zero, a
  representation with nondegenerate trace pairing and the trace of a twisted spanning lattice plus
  $`t` powers of $`\chi` has a block-diagonal lattice.

## References

* The folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: [New.Selmer.HasLiftTrace][SelmerHypotheses-611],
  the form on traces, and the source's block-diagonal lattice lemma.

[SelmerHypotheses-611]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean#L611
-/

public section

open Matrix

namespace MonoidHom

variable {G K ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

section CommSemiring

variable [Monoid G] [CommSemiring K]

/-- A representation {lean}`u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K` has *lift trace*
$`(\psi, R, t)` relative to the character {lean}`χ` when it is isomorphic to
$`(R \otimes \psi) \oplus \bigoplus_{e < t} \chi^e`: some
$`P \in \operatorname{GL}_{\iota \oplus \operatorname{Fin} t}(K)` has
$`u(g) P = P \cdot \operatorname{diag}(\psi(g) R(g), \chi(g)^0, \ldots, \chi(g)^{t-1})` for every
$`g`, the block-diagonal matrix being
{lean}`fun g : G => Matrix.fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g)`. -/
def HasLiftTrace (u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K) (χ ψ : G →* K)
    (R : G →* Matrix ι ι K) : Prop :=
  ∃ P : GL (ι ⊕ Fin t) K, ∀ g, u g * P = P * fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g)

/-- Unfolding {name}`MonoidHom.HasLiftTrace`: {lean}`u` has lift trace $`(\psi, R, t)` exactly when
some $`P \in \operatorname{GL}_{\iota \oplus \operatorname{Fin} t}(K)` has
$`u(g) P = P \cdot \operatorname{diag}(\psi(g) R(g), \chi(g)^0, \ldots, \chi(g)^{t-1})` for every
$`g`. -/
theorem hasLiftTrace_iff {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K} :
    u.HasLiftTrace χ ψ R ↔
      ∃ P : GL (ι ⊕ Fin t) K, ∀ g, u g * P = P * fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) :=
  Iff.rfl

/-- *The trace of a representation with lift trace* $`(\psi, R, t)` is
$`tr u(g) = \psi(g) tr R(g) + \sum_{e < t} \chi(g)^e`, the trace being invariant under conjugation.
-/
theorem HasLiftTrace.trace_eq {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K} (h : u.HasLiftTrace χ ψ R) (g : G) :
    (u g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ) := by
  obtain ⟨P, hP⟩ := h
  have hconj : u g = P * fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) *
      ((P⁻¹ : GL (ι ⊕ Fin t) K) : Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K) := by
    rw [← hP g, mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, trace_units_conj]
  simp [trace_fromBlocks]

end CommSemiring

variable [Group G] [Field K] [CharZero K]

/-- *The trace criterion for lift traces.* Over a field of characteristic zero, let {lean}`u` and
{lean}`R` be semisimple matrix representations of a group with
$`tr u(g) = \psi(g) tr R(g) + \sum_{e < t} \chi(g)^e` for every $`g`. Then {lean}`u` has lift trace
$`(\psi, R, t)`: it is conjugate to
$`g \mapsto \operatorname{diag}(\psi(g) R(g), \chi(g)^0, \ldots, \chi(g)^{t-1})`. -/
theorem HasLiftTrace.of_trace_eq {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K}
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι ⊕ Fin t)).toMonoidHom.comp u)]
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)]
    (h : ∀ g, (u g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ)) :
    u.HasLiftTrace χ ψ R := by
  set e := toLinAlgEquiv' (R := K) (n := ι)
  -- the twist `g ↦ ψ(g) R(g)`, as operators on `ι → K`, is semisimple
  set σ := Representation.charTwist ψ.toHomUnits (e.toMonoidHom.comp R)
  set φ := ((e.symm : Module.End K (ι → K) →ₐ[K] Matrix ι ι K).comp
    (AlgHom.fst K _ (Matrix (Fin t) (Fin t) K))).fromBlocks (AlgHom.snd K _ _)
  set ρ := MonoidHom.prod σ (χ.diagonalRep t)
  have hφ (g : G) : φ (ρ g) = fromBlocks (ψ g • R g) 0 0 (χ.diagonalRep t g) := by
    simp [φ, ρ, σ, e]
  have : (Representation.ofGL u.toHomUnits).IsSemisimpleRepresentation :=
    (Representation.ofGL_toHomUnits u) ▸ ‹_›
  obtain ⟨P, hP⟩ :=
    exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero u.toHomUnits ρ
      (fun _ hx ↦ eq_zero_of_mem_span_prod_of_forall_mul_mul_eq_zero σ (χ.diagonalRep t)
        (fun _ hy ↦ σ.eq_zero_of_mem_span_of_forall_mul_mul_eq_zero hy)
        (fun _ hy ↦ χ.eq_zero_of_mem_span_diagonalRep_of_forall_mul_mul_eq_zero hy) hx)
      φ fun g ↦ by simp [hφ, h g, trace_fromBlocks]
  exact ⟨P, fun g ↦ by simpa [hφ] using hP g⟩

/-- *Lift traces are detected by traces.* Over a field of characteristic zero, for semisimple matrix
representations {lean}`u` and {lean}`R` of a group, {lean}`u` is isomorphic to
$`(R \otimes \psi) \oplus \bigoplus_{e < t} \chi^e` exactly when
$`tr u(g) = \psi(g) tr R(g) + \sum_{e < t} \chi(g)^e` for every $`g`. -/
theorem hasLiftTrace_iff_trace_eq {u : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K} {χ ψ : G →* K}
    {R : G →* Matrix ι ι K}
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι ⊕ Fin t)).toMonoidHom.comp u)]
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)] :
    u.HasLiftTrace χ ψ R ↔ ∀ g, (u g).trace = ψ g * (R g).trace + ∑ e : Fin t, χ g ^ (e : ℕ) :=
  ⟨HasLiftTrace.trace_eq, HasLiftTrace.of_trace_eq⟩

/-- *Block-diagonal lattices.* Over a field {lean}`K` of characteristic zero, let
{lean}`f : O →+* K` be a ring homomorphism, {lean}`χ`, {lean}`ψ` (monoid homomorphisms from
{lean}`G` to {lean}`O`) characters and {lean}`R₀ : G →* Matrix ι ι O` a representation such that the
matrices $`\psi(g) R_0(g)` span $`M_{\iota}(O)`. Let {lean}`R'` be a matrix representation over
{lean}`K` whose trace pairing is nondegenerate on the span of its image, with
$`tr R'(g) = f(\psi(g) tr R_0(g) + \sum_{e < t} \chi(g)^e)` for every $`g`. Then some
$`P \in \operatorname{GL}_{\iota \oplus \operatorname{Fin} t}(K)` conjugates {lean}`R'` to the image
under {lean}`f` of the block-diagonal representation
$`g \mapsto \operatorname{diag}(\psi(g) R_0(g), \chi(g)^0, \ldots, \chi(g)^{t-1})` over {lean}`O`.
-/
theorem exists_mul_eq_mul_map_fromBlocks_of_trace_eq
    (R' : G →* Matrix (ι ⊕ Fin t) (ι ⊕ Fin t) K)
    (hR' : ∀ M ∈ Submodule.span K (Set.range R'), (∀ g, (M * R' g).trace = 0) → M = 0)
    {O : Type*} [CommSemiring O] (f : O →+* K) (χ ψ : G →* O) (R₀ : G →* Matrix ι ι O)
    (hspan : Submodule.span O (Set.range fun g ↦ ψ g • R₀ g) = ⊤)
    (htr : ∀ g, (R' g).trace = f (ψ g * (R₀ g).trace + ∑ e : Fin t, χ g ^ (e : ℕ))) :
    ∃ P : GL (ι ⊕ Fin t) K, ∀ g,
      R' g * P = P * (fromBlocks (ψ g • R₀ g) 0 0 (χ.diagonalRep t g)).map f := by
  set R : G →* Matrix ι ι K := f.mapMatrix.toMonoidHom.comp R₀
  -- `R` spans `M_ι(K)`, since the twisted matrices `f(ψ(g)) R(g)` already do
  have hR : Submodule.span K (Set.range R) = ⊤ := by
    refine eq_top_iff.mpr ((span_range_map_eq_top f hspan).ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨g, rfl⟩
    simpa [R, Matrix.map_smul'] using
      Submodule.smul_mem _ (f (ψ g)) (Submodule.subset_span (Set.mem_range_self (f := R) g))
  have := Matrix.isSemisimpleRepresentation_of_nondegenerate R' hR'
  have := Matrix.isSemisimpleRepresentation_of_span_range_eq_top R hR
  obtain ⟨P, hP⟩ := HasLiftTrace.of_trace_eq (u := R') (χ := (f : O →* K).comp χ)
    (ψ := (f : O →* K).comp ψ) (R := R) fun g ↦ by simp [htr g, R, AddMonoidHom.map_trace]
  refine ⟨P, fun g ↦ ?_⟩
  simpa [R, fromBlocks_map, Matrix.map_smul', diagonalRep_comp_ringHom] using hP g

end MonoidHom
