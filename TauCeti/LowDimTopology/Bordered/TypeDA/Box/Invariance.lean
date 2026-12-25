/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Hom
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
public import TauCeti.LowDimTopology.Bordered.TypeDA.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy invariance of $`P \boxtimes_I Q` in its first factor

For type DA bimodules $`{}^B P_A`, $`{}^B P'_A` and $`{}^A Q_C` over a ring of characteristic two, a
homomorphism $`f : P \to P'` induces a homomorphism $`f \boxtimes Q` of box tensor products taken
over $`R` on all the generator pairs ({name}`TauCeti.TypeDAHom.boxTypeDA`), and a homotopy $`H` a
homotopy $`H \boxtimes Q`. This file passes these maps to the box tensor products $`P \boxtimes_I Q`
and $`P' \boxtimes_I Q` over the idempotents of $`A`
({name}`TauCeti.TypeDAStructure.boxTensorTypeDA`), the bimodules of glued bordered three-manifolds,
and deduces that $`P \boxtimes_I Q` is invariant under homotopy equivalences of $`P` whose maps and
homotopies are compatible with right idempotents.

Let $`P` and $`P'` be compatible with right idempotents $`\operatorname{idemA}` and
$`\operatorname{idemA'}` of $`A` ({name}`TauCeti.TypeDAStructure.IsRightIdemCompatible`), and let
the idempotents of $`A` be orthogonal. The box tensor product $`P \boxtimes_I Q` is the restriction
of $`P \boxtimes Q` to the generators $`(y, z)` with matching idempotents
$`\operatorname{idemA}(y) = \operatorname{idem}_Q(z)`.

* *Closure.* If the coefficients of $`f` are compatible with right idempotents from
  $`\operatorname{idemA}` to $`\operatorname{idemA'}` ({name}`TauCeti.IsRightIdemCompatibleFamily`),
  then $`f \boxtimes Q` does not lead from a generator $`(y, z)` of $`P \boxtimes Q` with matching
  idempotents to a generator $`(y', z')` of $`P' \boxtimes Q` without
  ({forward}`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`): the
  coefficient of $`f \boxtimes Q` is a sum over cuts and paths of coefficients of $`f`. With no
  block, the path of generators of $`Q` is constant and the length-zero coefficient of $`f`
  preserves the right idempotents. Otherwise the last input of $`f` is an entry of $`Q` to $`z'`,
  which lies in $`A * \iota_A(\operatorname{idem}_Q(z'))`, and $`f` only sees it through its product
  with $`\iota_A(\operatorname{idemA'}(y'))`, which vanishes. The same holds for $`H \boxtimes Q`
  ({forward}`TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`).
* *The maps over the idempotents.* Hence $`f \boxtimes Q` restricts to a homomorphism
  $`f \boxtimes_I Q` from $`P \boxtimes_I Q` to $`P' \boxtimes_I Q`
  ({forward}`TauCeti.TypeDAHom.boxTensorTypeDA`), and $`H \boxtimes Q` to a homotopy
  $`H \boxtimes_I Q` ({forward}`TauCeti.TypeDAHom.Homotopy.boxTensorTypeDA`), by the restrictions
  {name}`TauCeti.TypeDAHom.restrict` and {name}`TauCeti.TypeDAHom.Homotopy.restrict`.
* *Composites and identities.* Restriction commutes with composites, the terms through generators
  without matching idempotents vanishing by closure, so
  $`(g \circ f) \boxtimes_I Q = (g \boxtimes_I Q) \circ (f \boxtimes_I Q)`
  ({forward}`TauCeti.TypeDAHom.boxTensorTypeDA_comp`), and $`\operatorname{id} \boxtimes_I Q` is the
  identity ({forward}`TauCeti.TypeDAHom.boxTensorTypeDA_id`), as for $`- \boxtimes Q`.
* *Homotopy invariance.* For a homotopy $`H` between $`g \circ f` and the identity of $`P`, the
  homotopy $`H \boxtimes_I Q` is one between $`(g \boxtimes_I Q) \circ (f \boxtimes_I Q)` and the
  identity of $`P \boxtimes_I Q`
  ({forward}`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDA_eq_comp_add_id`).

All the statements require the operations of $`P` and $`P'` and the coefficients of the
homomorphisms and homotopies to vanish from some arity on, as for $`- \boxtimes Q`.

## Main definitions

* {forward}`TauCeti.TypeDAHom.boxTensorTypeDA`: the homomorphism $`f \boxtimes_I Q` from
  $`P \boxtimes_I Q` to $`P' \boxtimes_I Q`.
* {forward}`TauCeti.TypeDAHom.Homotopy.boxTensorTypeDA`: the homotopy $`H \boxtimes_I Q` between
  $`f \boxtimes_I Q` and $`g \boxtimes_I Q`.

## Main results

* {forward}`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`:
  $`f \boxtimes Q` does not leave the generators with matching idempotents.
* {forward}`TauCeti.TypeDAHom.boxTensorTypeDA_comp`:
  $`(g \circ f) \boxtimes_I Q = (g \boxtimes_I Q) \circ (f \boxtimes_I Q)`.
* {forward}`TauCeti.TypeDAHom.boxTensorTypeDA_id`:
  $`\operatorname{id} \boxtimes_I Q = \operatorname{id}`.
* {forward}`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDA_eq_comp_add_id`:
  homotopy invariance of $`P \boxtimes_I Q` in $`P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type DA bimodules over the idempotents and their invariance under
  homotopy equivalences).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAHom

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Y' Y'' Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Y''] [DecidableEq Y''] [Fintype Z] [DecidableEq Z] {P : TypeDAStructure dA dB ιB Y}
  {P' : TypeDAStructure dA dB ιB Y'} {P'' : TypeDAStructure dA dB ιB Y''}
  (Q : TypeDAStructure dC dA ιA Z) [CharP R 2] {idemA : Y → T} {idemA' : Y' → T}
  {idemA'' : Y'' → T} (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
  (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hP' : ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)

/-! ### Closure of the generators with matching idempotents -/

section Closure

include hιA in
/-- *$`f \boxtimes Q` does not leave the generators with matching idempotents.* If the coefficients
of {lean}`f` are compatible with right idempotents from {lean}`idemA` to {lean}`idemA'` and the
idempotents of {lean}`A` are orthogonal, the coefficient of $`f \boxtimes Q` from a generator
$`(y, z)` with $`\operatorname{idemA}(y) = \operatorname{idem}_Q(z)` to a generator $`(y', z')` with
$`\operatorname{idemA'}(y') \ne \operatorname{idem}_Q(z')` vanishes. -/
theorem boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily (f : TypeDAHom P P')
    (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA') (n : ℕ) (c : Fin n → C)
    {p : Y × Z} {q : Y' × Z} (hp : idemA p.1 = Q.idem p.2) (hq : idemA' q.1 ≠ Q.idem q.2) :
    (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q = 0 := by
  obtain ⟨K, hK⟩ := hf
  rw [boxTypeDA_coeff_eq_sum Q hdB hP hP' f ⟨K, hK⟩ hK]
  exact Q.sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily f.coeff hfc hιA K n c hp hq

include hιA in
/-- *$`H \boxtimes Q` does not leave the generators with matching idempotents*, for a homotopy
{lean}`H` whose coefficients are compatible with right idempotents from {lean}`idemA` to
{lean}`idemA'`, as for $`f \boxtimes Q`
({name}`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`). -/
theorem Homotopy.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily {f g : TypeDAHom P P'}
    (H : f.Homotopy g) (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
    (hHc : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA') (n : ℕ) (c : Fin n → C)
    {p : Y × Z} {q : Y' × Z} (hp : idemA p.1 = Q.idem p.2) (hq : idemA' q.1 ≠ Q.idem q.2) :
    (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q = 0 := by
  obtain ⟨K, hK⟩ := hH
  rw [Homotopy.boxTypeDA_coeff_eq_sum Q hdB hP hP' H hι hdι hf hg ⟨K, hK⟩ hK]
  exact Q.sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily H.coeff hHc hιA K n c hp hq

end Closure

/-! ### The homomorphism $`f \boxtimes_I Q` -/

variable [DecidableEq T] (hPc : P.IsRightIdemCompatible ιA idemA)
  (hPc' : P'.IsRightIdemCompatible ιA idemA')

section Hom

/-- *The homomorphism $`f \boxtimes_I Q` induced on box tensor products over the idempotents* by a
homomorphism $`f : P \to P'` of type DA bimodules whose coefficients vanish from some arity on and
are compatible with right idempotents from {lean}`idemA` to {lean}`idemA'`, from $`P \boxtimes_I Q`
to $`P' \boxtimes_I Q` ({name}`TauCeti.TypeDAStructure.boxTensorTypeDA`): the restriction of
$`f \boxtimes Q` ({name}`TauCeti.TypeDAHom.boxTypeDA`) to the generators with matching idempotents,
which it does not leave
({name}`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`). -/
noncomputable def boxTensorTypeDA (f : TypeDAHom P P') (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA') :
    TypeDAHom (P.boxTensorTypeDA Q hPc hιA hdB hP) (P'.boxTensorTypeDA Q hPc' hιA hdB hP') :=
  (f.boxTypeDA Q hdB hP hP' hf).restrict (P.boxTensorTypeDA_eq_restrict Q).symm
    (P'.boxTensorTypeDA_eq_restrict Q).symm fun n c _ _ hp hq =>
      boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily Q hιA hdB hP hP' f hf hfc n c hp hq

/-- The coefficients of $`f \boxtimes_I Q` are those of $`f \boxtimes Q` between generators with
matching idempotents. -/
@[simp]
theorem boxTensorTypeDA_coeff (f : TypeDAHom P P') (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA') (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {q : Y' × Z // idemA' q.1 = Q.idem q.2}) :
    (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc).coeff n c p q =
      (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q := by
  rw [boxTensorTypeDA, restrict_coeff]

/-- *The identity induces the identity*: for idempotents $`\iota_B(s)` that are idempotent cycles,
$`\operatorname{id} \boxtimes_I Q` is the identity homomorphism of $`P \boxtimes_I Q`. -/
@[simp]
theorem boxTensorTypeDA_id (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0) :
    (id P hι hdι).boxTensorTypeDA Q hιA hdB hP hP hPc hPc
        (exists_forall_ge_id_coeff_eq_zero P hι hdι) (isRightIdemCompatibleFamily_id hι hdι idemA) =
      id (P.boxTensorTypeDA Q hPc hιA hdB hP) hι hdι := by
  ext n c p q
  rw [boxTensorTypeDA_coeff, boxTypeDA_id Q hdB hP hι hdι,
    ← restrict_id (hU := (P.boxTensorTypeDA_eq_restrict Q).symm) hι hdι, restrict_coeff]

/-- *Composites go to composites*:
$`(g \circ f) \boxtimes_I Q = (g \boxtimes_I Q) \circ (f \boxtimes_I Q)` for homomorphisms
$`f : P \to P'` and $`g : P' \to P''` whose coefficients vanish from some arity on and are
compatible with right idempotents, the idempotents $`\iota_B(s)` being idempotent cycles. The
composite of the restrictions only passes through generators of $`P' \boxtimes Q` with matching
idempotents, which $`f \boxtimes Q` does not leave. -/
theorem boxTensorTypeDA_comp (hP'' : ∃ K, ∀ k, K ≤ k → P''.coeff k = 0)
    (hPc'' : P''.IsRightIdemCompatible ιA idemA'') (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hgc : IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA'') :
    (g.comp f hdB).boxTensorTypeDA Q hιA hdB hP hP'' hPc hPc''
        (exists_forall_ge_comp_coeff_eq_zero hdB hf hg)
        (isRightIdemCompatibleFamily_comp hdB hfc hgc) =
      (g.boxTensorTypeDA Q hιA hdB hP' hP'' hPc' hPc'' hg hgc).comp
        (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc) hdB := by
  rw [boxTensorTypeDA, boxTensorTypeDA, boxTensorTypeDA, restrict_comp]
  ext n c p q
  rw [restrict_coeff, restrict_coeff, boxTypeDA_comp Q hdB hP hP' hP'' hι hdι g f hf hg]

end Hom

/-! ### The homotopy $`H \boxtimes_I Q` -/

namespace Homotopy

variable {f g : TypeDAHom P P'} (H : f.Homotopy g) (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0) (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
  (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0) (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
  (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
  (hgc : IsRightIdemCompatibleFamily g.coeff ιA idemA idemA')
  (hHc : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')

/-- *The homotopy $`H \boxtimes_I Q` between $`f \boxtimes_I Q` and $`g \boxtimes_I Q`* induced by a
homotopy {lean}`H` between homomorphisms {lean}`f` and {lean}`g` of type DA bimodules, for
idempotents $`\iota_B(s)` that are idempotent cycles, and coefficients of {lean}`f`, {lean}`g` and
{lean}`H` vanishing from some arity on and compatible with right idempotents: the restriction of
$`H \boxtimes Q` ({name}`TauCeti.TypeDAHom.Homotopy.boxTypeDA`) to the generators with matching
idempotents. -/
noncomputable def boxTensorTypeDA :
    (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc).Homotopy
      (g.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hg hgc) :=
  (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).restrict fun n c _ _ hp hq =>
    boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily Q hιA hdB hP hP' H hι hdι hf hg hH hHc
      n c hp hq

/-- The coefficients of $`H \boxtimes_I Q` are those of $`H \boxtimes Q` between generators with
matching idempotents. -/
@[simp]
theorem boxTensorTypeDA_coeff (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {q : Y' × Z // idemA' q.1 = Q.idem q.2}) :
    (H.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hι hdι hf hg hH hfc hgc hHc).coeff n c p q =
      (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q := by
  rw [boxTensorTypeDA, restrict_coeff]

end Homotopy

/-! ### Homotopy invariance in the first factor -/

namespace Homotopy

/-- *Homotopy invariance of $`P \boxtimes_I Q` in {lean}`P`.* Let $`f : P \to P'` and
$`g : P' \to P` be homomorphisms of type DA bimodules and {lean}`H` a homotopy between $`g \circ f`
and the identity of {lean}`P`, all with coefficients vanishing from some arity on and compatible
with right idempotents, the idempotents $`\iota_B(s)` being idempotent cycles and those of {lean}`A`
orthogonal. Then $`H \boxtimes_I Q` is a homotopy between
$`(g \boxtimes_I Q) \circ (f \boxtimes_I Q)` and the identity of $`P \boxtimes_I Q`:
$`\partial(H \boxtimes_I Q) = (g \boxtimes_I Q) \circ (f \boxtimes_I Q) + \operatorname{id}`.
Applied with {lean}`P` and {lean}`P'` in both orders, a homotopy equivalence from {lean}`P` to
{lean}`P'` whose maps and homotopies are compatible with right idempotents induces one from
$`P \boxtimes_I Q` to $`P' \boxtimes_I Q`. -/
theorem morphismDifferential_boxTensorTypeDA_eq_comp_add_id (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) {f : TypeDAHom P P'} {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι)) (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0) (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hgc : IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA)
    (hHc : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA) (n : ℕ) (c : Fin n → C) :
    (P.boxTensorTypeDA Q hPc hιA hdB hP).morphismDifferential (P.boxTensorTypeDA Q hPc hιA hdB hP)
        (H.boxTensorTypeDA Q hιA hdB hP hP hPc hPc hι hdι
          (exists_forall_ge_comp_coeff_eq_zero hdB hf hg)
          (exists_forall_ge_id_coeff_eq_zero P hι hdι) hH
          (isRightIdemCompatibleFamily_comp hdB hfc hgc)
          (isRightIdemCompatibleFamily_id hι hdι idemA) hHc).coeff n c =
      ((g.boxTensorTypeDA Q hιA hdB hP' hP hPc' hPc hg hgc).comp
          (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc) hdB).coeff n c +
        (id (P.boxTensorTypeDA Q hPc hιA hdB hP) hι hdι).coeff n c := by
  rw [Homotopy.morphismDifferential_eq, boxTensorTypeDA_comp Q hιA hdB hP hP' hPc hPc' hP hPc hι hdι
    g f hf hg hfc hgc, boxTensorTypeDA_id]

end Homotopy

end TypeDAHom

end TauCeti
