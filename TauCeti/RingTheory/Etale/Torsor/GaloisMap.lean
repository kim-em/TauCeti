/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Basic
public import TauCeti.RingTheory.Invariant.IterTensorToPi

set_option doc.verso true

/-!
# The Galois isomorphisms of a finite étale torsor

Let $`B` be a finite étale $`G`-torsor over $`A` ({name}`TauCeti.Algebra.IsFiniteEtaleTorsor` $`G`
$`A` $`B`). Then $`\operatorname{Spec} B \times_{\operatorname{Spec} A} \operatorname{Spec} B` is
the disjoint union of $`|G|` copies of $`\operatorname{Spec} B`, and more generally the
$`(k + 1)`-fold fibre power of $`\operatorname{Spec} B` over $`\operatorname{Spec} A` is the
disjoint union of $`|G|^k` copies. This file packages these identifications as algebra isomorphisms:

* {forward}`TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap` $`G` $`A` $`B`, the Galois
  $`B`-algebra isomorphism $`B \otimes_A B \simeq (G \to B)`,
  $`b \otimes b' \mapsto (g \mapsto b \cdot g \cdot b')`;
* {forward}`TauCeti.Algebra.IsFiniteEtaleTorsor.iterGaloisMap` $`G` $`A` $`B` $`k`, the iterated
  Galois $`A`-algebra isomorphism
  $`\bigotimes_{A, i \in \mathrm{Fin}(k + 1)} B \simeq ((\mathrm{Fin}(k) \to G) \to B)`,
  $`b_0 \otimes b_1 \otimes \cdots \otimes b_k \mapsto ((g_i)_i \mapsto b_0 \cdot \prod_i g_i \cdot b_{i+1})`.

The cases $`k = 0, 1, 2` of the iterated isomorphism describe the cover, its fibre square and its
fibre cube, the rings on which descent data along a torsor live. Each group coordinate is measured
from the zeroth tensor factor (vertex coordinates): on spectra the copy indexed by
$`(g_0, \ldots, g_{k-1})` consists of the points
$`(x, g_0^{-1} \cdot x, \ldots, g_{k-1}^{-1} \cdot x)`.

## References

* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. *52* (1965), 15–33, §1.
* P. Scholze, _Étale cohomology of diamonds_, Lemma 15.3 and the proof of Proposition 15.4.
-/

public section

open TensorProduct PiTensorProduct

namespace TauCeti.Algebra.IsFiniteEtaleTorsor

variable (G A B : Type*) [Group G] [Finite G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [h : IsFiniteEtaleTorsor G A B]

/-- The Galois isomorphism {lean}`B ⊗[A] B ≃ₐ[B] (G → B)`,
$`b \otimes b' \mapsto (g \mapsto b \cdot g \cdot b')`, of a finite étale {lean}`G`-torsor:
$`\operatorname{Spec} B \times_{\operatorname{Spec} A} \operatorname{Spec} B` is the disjoint union
of $`|G|` copies of $`\operatorname{Spec} B`. -/
noncomputable def galoisMap : B ⊗[A] B ≃ₐ[B] (G → B) :=
  AlgEquiv.ofBijective _ h.bijective_tensorToPi

variable {G A B}

/-- The underlying map of {name}`galoisMap` is the Galois map
{name}`TauCeti.MulSemiringAction.tensorToPi`. -/
theorem coe_galoisMap : ⇑(galoisMap G A B) = MulSemiringAction.tensorToPi A B G := (rfl)

@[simp]
theorem galoisMap_tmul (b b' : B) (g : G) : galoisMap G A B (b ⊗ₜ b') g = b * g • b' := by
  simp [coe_galoisMap]

variable (G A B) in
/-- The iterated Galois $`A`-algebra isomorphism $`B^{\otimes(k+1)} \simeq (G^k \to B)` of a finite
étale {lean}`G`-torsor,
$`b_0 \otimes b_1 \otimes \cdots \otimes b_k \mapsto ((g_i)_i \mapsto b_0 \cdot \prod_i g_i \cdot b_{i+1})`:
the $`(k + 1)`-fold fibre power of $`\operatorname{Spec} B` over $`\operatorname{Spec} A` is the
disjoint union of $`|G|^k` copies of $`\operatorname{Spec} B`. -/
noncomputable def iterGaloisMap (k : ℕ) : (⨂[A] _ : Fin (k + 1), B) ≃ₐ[A] ((Fin k → G) → B) :=
  AlgEquiv.ofBijective _ (MulSemiringAction.iterTensorToPi_bijective h.bijective_tensorToPi k)

/-- The underlying map of {name}`iterGaloisMap` is {name}`TauCeti.MulSemiringAction.iterTensorToPi`.
-/
theorem coe_iterGaloisMap (k : ℕ) :
    ⇑(iterGaloisMap G A B k) = MulSemiringAction.iterTensorToPi A B G k := (rfl)

/-- The iterated Galois isomorphism on a pure tensor $`b_0 \otimes b_1 \otimes \cdots \otimes b_k`.
-/
@[simp]
theorem iterGaloisMap_tprod {k : ℕ} (b : Fin (k + 1) → B) (g : Fin k → G) :
    iterGaloisMap G A B k (tprod A b) g = b 0 * ∏ i, g i • b i.succ := by
  simp [coe_iterGaloisMap]

end TauCeti.Algebra.IsFiniteEtaleTorsor
