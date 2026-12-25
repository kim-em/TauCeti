/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Top exterior powers of a short exact sequence

For a short exact sequence $`0 \to U \to V \to W \to 0` of finite-dimensional vector spaces, with
maps $`f : U \to V` and $`g : V \to W`, write $`a = \dim U` and $`c = \dim W`. There is a canonical
isomorphism of lines $`\bigwedge^a U \otimes \bigwedge^c W \simeq \bigwedge^{a+c} V`,
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c) \mapsto f u_1 \land \cdots \land f u_a \land v_1 \land \cdots \land v_c`,
where $`v_j` is any lift of $`w_j` along $`g`. Since $`a + c = \dim V`, this identifies the tensor
product of the top exterior powers of $`U` and $`W` with the top exterior power of $`V`. The factor
of the subspace comes first.

For the analogous comparison over a commutative ring with explicit finite bases, see
{name}`TauCeti.exteriorPower.shortExactEquivOfBasis`.

This is the determinant-line identity $`\det V \cong \det U \otimes \det W`. It is the
linear-algebra input for comparing determinant lines along exact sequences, such as the
kernel/cokernel sequence of a stabilized Fredholm operator, and for orienting a vector space from
orientations of a subspace and of the quotient.

## Main declarations

* {forward}`TauCeti.exteriorPower.shortExactEquiv`: the isomorphism
  $`\bigwedge^a U \otimes \bigwedge^c W \simeq \bigwedge^{a+c} V`.
* {forward}`TauCeti.exteriorPower.shortExactEquiv_tmul_ιMulti`: its value on exterior products, for
  arbitrary lifts.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

open Module TensorProduct exteriorPower

namespace TauCeti

namespace exteriorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W}

/-- For a short exact sequence $`0 \to U \to V \to W \to 0` of finite-dimensional vector spaces, the
canonical isomorphism $`\bigwedge^a U \otimes \bigwedge^c W \simeq \bigwedge^{a+c} V`, where
$`a = \dim U` and $`c = \dim W`. It sends
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c)` to
$`f u_1 \land \cdots \land f u_a \land v_1 \land \cdots \land v_c` for any lifts $`v_j` of the
$`w_j` along {lean}`g` ({forward}`TauCeti.exteriorPower.shortExactEquiv_tmul_ιMulti`). -/
noncomputable def shortExactEquiv [FiniteDimensional K U] [FiniteDimensional K W]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ⋀[K]^(finrank K U) U ⊗[K] ⋀[K]^(finrank K W) W ≃ₗ[K]
      ⋀[K]^(finrank K U + finrank K W) V :=
  shortExactEquivOfBasis hf hfg hg (Module.finBasis K U) (Module.finBasis K W)

variable [FiniteDimensional K U] [FiniteDimensional K W] (hf : Function.Injective f)
  (hfg : Function.Exact f g) (hg : Function.Surjective g)

/-- {name}`TauCeti.exteriorPower.shortExactEquiv` sends
$`(u_1 \land \cdots \land u_a) \otimes (w_1 \land \cdots \land w_c)` to
$`f u_1 \land \cdots \land f u_a \land v_1 \land \cdots \land v_c` for every choice of lifts $`v_j`
of the $`w_j` along {lean}`g`. -/
theorem shortExactEquiv_tmul_ιMulti (u : Fin (finrank K U) → U) (w : Fin (finrank K W) → W)
    (v : Fin (finrank K W) → V) (hv : ∀ j, g (v j) = w j) :
    shortExactEquiv hf hfg hg (ιMulti K _ u ⊗ₜ ιMulti K _ w) =
      ιMulti K _ (Fin.append (f ∘ u) v) := by
  have hgv : g ∘ v = w := funext hv
  rw [← hgv]
  exact shortExactEquivOfBasis_tmul_ιMulti hf hfg hg
    (Module.finBasis K U) (Module.finBasis K W) u v

/-- {name}`TauCeti.exteriorPower.shortExactEquiv` sends
$`(u_1 \land \cdots \land u_a) \otimes (g v_1 \land \cdots \land g v_c)` to
$`f u_1 \land \cdots \land f u_a \land v_1 \land \cdots \land v_c`. -/
@[simp]
theorem shortExactEquiv_tmul_ιMulti_comp (u : Fin (finrank K U) → U)
    (v : Fin (finrank K W) → V) :
    shortExactEquiv hf hfg hg (ιMulti K _ u ⊗ₜ ιMulti K _ (g ∘ v)) =
      ιMulti K _ (Fin.append (f ∘ u) v) :=
  shortExactEquiv_tmul_ιMulti hf hfg hg u _ v fun _ ↦ rfl

/-- The inverse of {name}`TauCeti.exteriorPower.shortExactEquiv` splits
$`f u_1 \land \cdots \land f u_a \land v_1 \land \cdots \land v_c` as
$`(u_1 \land \cdots \land u_a) \otimes (g v_1 \land \cdots \land g v_c)`. -/
@[simp]
theorem shortExactEquiv_symm_ιMulti (u : Fin (finrank K U) → U) (v : Fin (finrank K W) → V) :
    (shortExactEquiv hf hfg hg).symm (ιMulti K _ (Fin.append (f ∘ u) v)) =
      ιMulti K _ u ⊗ₜ ιMulti K _ (g ∘ v) :=
  (LinearEquiv.symm_apply_eq _).2 (shortExactEquiv_tmul_ιMulti_comp hf hfg hg u v).symm

end exteriorPower

end TauCeti
