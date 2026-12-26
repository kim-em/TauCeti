/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.TwoStrand
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RepresentationTheory.Tensor.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# The cap, the cup, and the Brauer relations on the tensor square

The orthogonal group acts on $`V = k^n` preserving the coordinate dot product, and the dot product
is a map $`V \otimes V \to k`: read as a diagram it is a *cap*, an arc joining the two bottom
points. The dual copairing $`k \to V \otimes V`, the *cup* $`1 \mapsto \sum_j e_j \otimes e_j`, is
the same arc drawn at the top. It is the coordinate form read backwards rather than an inverse of
the cap: the two have different sources and targets, and the composite
$`\operatorname{cap} \circ \operatorname{cup}` is multiplication by $`n`, not the identity.
Composing a cap with a cup gives the diagram $`e` on two strands, and permuting the two tensor
factors gives the crossing $`s`. Together with the identity these are the three Brauer diagrams on
two strands, and this file proves the three relations they satisfy on $`V^{\otimes2}`,

$`s \cdot s = 1`, $`e \cdot e = \delta \cdot e`, $`s \cdot e = e \cdot s = e`, with the loop value
$`\delta = n = \dim V`,

together with the invariance of the cap and the cup under the orthogonal group, from which $`e`
commutes with the diagonal orthogonal action. The loop value is where the dimension enters: a
closed loop, a cup stacked under a cap, evaluates to the trace $`n` of the dot product.

The cap, the cup and the relations need no subtraction, so they are stated over a commutative
semiring, as are the two invariance statements for a bare matrix; only the two statements that an
antisymmetric tensor is killed by the cap, which do subtract, and the orthogonal group itself need
a commutative ring.

The two invariance statements are recorded for a bare matrix rather than only for an element of
the orthogonal group {name}`Matrix.orthogonalGroup` of $`n \times n` matrices over $`k`, because
they consume the defining identity from opposite sides: the cap is preserved by every $`A` with
$`A^T \cdot A = 1`, and the cup by every $`A` with $`A \cdot A^T = 1`. The two conditions are
equivalent, and Mathlib's orthogonal group records both, but which side a proof uses is the
visible difference between contracting a pair of inputs and expanding a pair of outputs.

The crossing is _not_ given a name of its own: it is the permutation action
{name}`TauCeti.permTensorAction` on $`V^{\otimes 2}` of the transposition {name}`Equiv.swap` of
$`0` and $`1`, which is exactly the statement that the symmetric group sits inside the Brauer
algebra as the diagrams with no arc.

## Main definitions

* {forward}`TauCeti.orthogonalCap`: the cap $`V \otimes V \to k`, the coordinate dot product.
* {forward}`TauCeti.orthogonalCup`: the cup $`k \to V \otimes V`,
  $`1 \mapsto \sum_j e_j \otimes e_j`.
* {forward}`TauCeti.orthogonalCupCap`: the Brauer generator $`e`, the composite
  $`\operatorname{cup} \circ_{\ell} \operatorname{cap}` of a cap on the two inputs with a cup on the
  two outputs.

## Main results

* {forward}`TauCeti.orthogonalCap_comp_orthogonalCup`: the loop value,
  $`\operatorname{cap} \circ \operatorname{cup} = n`.
* {forward}`TauCeti.orthogonalCup_injective`: the cup is injective as soon as $`V \ne 0`, so a cup
  may be cancelled from the top of a diagram, and {forward}`TauCeti.orthogonalCap_surjective`: the
  cap is surjective there, its companion.
* {forward}`TauCeti.range_orthogonalCup`: the image of the cup is the line spanned by the invariant
  form.
* {forward}`TauCeti.sub_permTensorAction_swap_mem_ker_orthogonalCap` and
  {forward}`TauCeti.mem_ker_orthogonalCap_of_permTensorAction_swap_eq_neg`: the antisymmetrization
  $`x - s(x)` of any tensor is killed by the cap, and so is every antisymmetric tensor once $`2` is
  regular, the cap being symmetric.
* {forward}`TauCeti.orthogonalCupCap_mul_self`: $`e \cdot e = n \cdot e`.
* {forward}`TauCeti.ker_orthogonalCupCap` and {forward}`TauCeti.range_orthogonalCupCap`: the
  generator $`e` has the same kernel as the cap and the same image as the cup, so the kernel and
  image calculus of $`e` never leaves the cap/cup level.
* {forward}`TauCeti.permTensorAction_swap_mul_orthogonalCupCap` and
  {forward}`TauCeti.orthogonalCupCap_mul_permTensorAction_swap`: $`s \cdot e = e` and
  $`e \cdot s = e`.
* {forward}`TauCeti.permTensorAction_swap_mul_self`: $`s \cdot s = 1`.
* {forward}`TauCeti.orthogonalCap_comp_piTensorProductMap` and
  {forward}`TauCeti.piTensorProductMap_comp_orthogonalCup`: the cap and the cup are invariant.
* {forward}`TauCeti.commute_orthogonalCupCap_tensorPower`: the generator $`e` commutes with the
  diagonal action of the orthogonal group. The corresponding statement for the crossing $`s` is the
  restriction along {name}`TauCeti.orthogonalGroupToGL` of the general-linear
  {name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic")}`TauCeti.commute_permTensorAction_tensorPowerRep`,
  in {module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic`.

## References

* {cite "brauer1937"}[R. Brauer, _On algebras which are connected with the semisimple continuous
  groups_], Annals of Mathematics 38 (1937), 857-872.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_, Springer GTM 255
  (2009), Chapter 9.
-/

public section

open Matrix
open scoped TensorProduct

universe u

namespace TauCeti

variable (k : Type u) (n : ℕ)

section CommSemiring

variable [CommSemiring k]

section Cap

/-- The coordinate dot product as a multilinear map on two copies of $`k^n`. This is an
implementation detail of {forward}`TauCeti.orthogonalCap`; the public interface is
{forward}`TauCeti.orthogonalCap_tprod`. -/
private noncomputable def orthogonalCapMultilinear :
    MultilinearMap (RingHom.id k) (fun _ : Fin 2 => (Fin n → k)) k :=
  ∑ j : Fin n,
    (MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap fun _ : Fin 2 => LinearMap.proj j

private theorem orthogonalCapMultilinear_apply (v : Fin 2 → (Fin n → k)) :
    orthogonalCapMultilinear k n v = v 0 ⬝ᵥ v 1 := by
  simp [orthogonalCapMultilinear, Fin.prod_univ_two, dotProduct]

/-- *The cap*: the coordinate dot product, read as a linear map on the tensor square. It is the
invariant symmetric form of the orthogonal group, drawn as an arc joining the two bottom points
of a Brauer diagram. -/
noncomputable def orthogonalCap : (⨂[k]^2 (Fin n → k)) →ₗ[k] k :=
  PiTensorProduct.lift (orthogonalCapMultilinear k n)

@[simp]
theorem orthogonalCap_tprod (v : Fin 2 → (Fin n → k)) :
    orthogonalCap k n (PiTensorProduct.tprod k v) = v 0 ⬝ᵥ v 1 := by
  rw [orthogonalCap, PiTensorProduct.lift.tprod, orthogonalCapMultilinear_apply]

/-- *The cap is surjective* once there is a coordinate to contract: it sends the pure tensor
$`e_0 \otimes e_0` of the first standard basis vector with itself to $`1`. No invertibility of the
loop value is needed, which is why the codimension counts downstream survive in every
characteristic. -/
theorem orthogonalCap_surjective [NeZero n] : Function.Surjective (orthogonalCap k n) := by
  intro c
  refine ⟨c • PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single (0 : Fin n) (1 : k), ?_⟩
  rw [map_smul, orthogonalCap_tprod]
  simp

end Cap

section Cup

/-- *The cup*: the copairing $`1 \mapsto \sum_j e_j \otimes e_j` dual to the cap, drawn as an arc
joining the two top points of a Brauer diagram. It is not an inverse of the cap — the two have
different sources and targets, and {forward}`TauCeti.orthogonalCap_comp_orthogonalCup` computes
their composite to be multiplication by {lean}`n`. -/
noncomputable def orthogonalCup : k →ₗ[k] (⨂[k]^2 (Fin n → k)) :=
  LinearMap.toSpanSingleton k _
    (∑ j : Fin n, PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k))

@[simp]
theorem orthogonalCup_apply (c : k) :
    orthogonalCup k n c =
      c • ∑ j : Fin n, PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k) :=
  (rfl)

theorem orthogonalCup_apply_one :
    orthogonalCup k n 1 =
      ∑ j : Fin n, PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k) := by
  rw [orthogonalCup_apply, one_smul]

/-- The product of the first coordinates of the two factors, as a linear functional on the tensor
square. This is an implementation detail of {forward}`TauCeti.orthogonalCup_injective`, where it is
the left inverse that reads a scalar back off its cup. -/
private noncomputable def firstCoordProd [NeZero n] : (⨂[k]^2 (Fin n → k)) →ₗ[k] k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap fun _ : Fin 2 =>
      LinearMap.proj (0 : Fin n))

private theorem firstCoordProd_orthogonalCup [NeZero n] (c : k) :
    firstCoordProd k n (orthogonalCup k n c) = c := by
  have hterm : ∀ j : Fin n, firstCoordProd k n
      (PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k)) =
      if (0 : Fin n) = j then 1 else 0 := by
    intro j
    rw [firstCoordProd, PiTensorProduct.lift.tprod]
    simp [Pi.single_apply]
  rw [orthogonalCup_apply, map_smul, map_sum]
  simp [hterm]

/-- *The cup is injective* as soon as $`V \ne 0`: the product of the first coordinates of the two
factors takes the value $`1` on $`\sum_j e_j \otimes e_j`, so it is a left inverse of the cup. A cup
may therefore be cancelled from the top of a diagram, which is what turns the vanishing of the
Brauer generator $`e` into the vanishing of the cap. -/
theorem orthogonalCup_injective [NeZero n] : Function.Injective (orthogonalCup k n) := by
  intro a b hab
  rw [← firstCoordProd_orthogonalCup k n a, ← firstCoordProd_orthogonalCup k n b, hab]

/-- The image of the cup is the line spanned by the invariant form $`\sum_j e_j \otimes e_j`, the
cup being multiplication by that form. -/
theorem range_orthogonalCup :
    LinearMap.range (orthogonalCup k n) = Submodule.span k {orthogonalCup k n 1} := by
  have h : orthogonalCup k n =
      LinearMap.toSpanSingleton k (⨂[k]^2 (Fin n → k)) (orthogonalCup k n 1) :=
    LinearMap.ext_ring (by rw [LinearMap.toSpanSingleton_apply, one_smul])
  rw [← LinearMap.range_toSpanSingleton (R := k) (orthogonalCup k n 1), ← h]

end Cup

section Loop

/-- *The loop value.* A cup stacked under a cap closes into a loop, and the loop evaluates to
the trace {lean}`n` of the coordinate dot product. -/
theorem orthogonalCap_comp_orthogonalCup_apply (c : k) :
    orthogonalCap k n (orthogonalCup k n c) = (n : k) * c := by
  rw [orthogonalCup_apply, map_smul, map_sum]
  have h : ∀ j : Fin n,
      orthogonalCap k n (PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k)) = 1 := by
    intro j
    rw [orthogonalCap_tprod]
    simp
  simp [h, mul_comm]

/-- The loop value, as an identity of linear maps: $`\operatorname{cap} \circ \operatorname{cup}` is
multiplication by {lean}`n`. -/
theorem orthogonalCap_comp_orthogonalCup :
    orthogonalCap k n ∘ₗ orthogonalCup k n = (n : k) • LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  rw [LinearMap.comp_apply, orthogonalCap_comp_orthogonalCup_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul]

end Loop

section Generators

/-- *The Brauer generator $`e`* on two strands: a cap on the two inputs followed by a cup on the two
outputs. The name follows the written order of the composite
$`\operatorname{cup} \circ_{\ell} \operatorname{cap}`, as in
{name}`TauCeti.orthogonalCap_comp_orthogonalCup` for the loop. -/
noncomputable def orthogonalCupCap : Module.End k (⨂[k]^2 (Fin n → k)) :=
  orthogonalCup k n ∘ₗ orthogonalCap k n

@[simp]
theorem orthogonalCupCap_apply (x : ⨂[k]^2 (Fin n → k)) :
    orthogonalCupCap k n x = orthogonalCup k n (orthogonalCap k n x) :=
  (rfl)

/-- *The kernel of the Brauer generator $`e = \operatorname{cup} \circ \operatorname{cap}` is the
kernel of the cap alone*: the cup may be cancelled from the top of the diagram, being injective once
$`V \ne 0`; and in dimension zero the cap is itself the zero map, so both kernels are everything. -/
theorem ker_orthogonalCupCap :
    LinearMap.ker (orthogonalCupCap k n) = LinearMap.ker (orthogonalCap k n) := by
  ext x
  simp only [LinearMap.mem_ker, orthogonalCupCap_apply]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  rcases eq_zero_or_neZero n with rfl | hn
  · have hcap : orthogonalCap k 0 = 0 := by
      ext v
      simp
    simp [hcap]
  · exact orthogonalCup_injective k n (by rw [h, map_zero])

/-- *The image of the Brauer generator $`e = \operatorname{cup} \circ \operatorname{cap}` is the
image of the cup alone*, the cap being surjective once $`V \ne 0`. For $`n = 0` the cup is the zero
map and both images are {lean}`(⊥ : Submodule k (⨂[k]^2 (Fin n → k)))`. -/
theorem range_orthogonalCupCap :
    LinearMap.range (orthogonalCupCap k n) = LinearMap.range (orthogonalCup k n) := by
  rw [orthogonalCupCap]
  obtain _ | m := n
  · have hcup : orthogonalCup k 0 = 0 := LinearMap.ext_ring (by simp)
    rw [hcup, LinearMap.zero_comp, LinearMap.range_zero, LinearMap.range_zero]
  · rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top_of_surjective _ (orthogonalCap_surjective k (m + 1)))]

/-- *The relation $`e^2 = \delta e`* at the loop value $`\delta = n`: the middle of $`e \cdot e` is
a closed loop. -/
@[simp]
theorem orthogonalCupCap_mul_self :
    orthogonalCupCap k n * orthogonalCupCap k n = (n : k) • orthogonalCupCap k n := by
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, LinearMap.smul_apply, orthogonalCupCap_apply, orthogonalCupCap_apply,
    orthogonalCap_comp_orthogonalCup_apply, ← smul_eq_mul, map_smul]

/-- *The relation $`s^2 = 1`*: the crossing is an involution.

This and the two absorption relations below are deliberately not {tactic}`simp` lemmas: the existing
{name}`TauCeti.permTensorAction_apply` rewrites {lean}`permTensorAction k n 2 (Equiv.swap 0 1)` to a
{name}`PiTensorProduct.reindex`, so their left-hand sides are not in {tactic}`simp`-normal form. -/
theorem permTensorAction_swap_mul_self :
    permTensorAction k n 2 (Equiv.swap 0 1) * permTensorAction k n 2 (Equiv.swap 0 1) = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- The crossing fixes the cup: the cup joins the two top points, and swapping them is the same
arc. -/
theorem permTensorAction_swap_comp_orthogonalCup :
    permTensorAction k n 2 (Equiv.swap 0 1) ∘ₗ orthogonalCup k n = orthogonalCup k n := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, orthogonalCup_apply_one, map_sum,
    permTensorAction_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]

/-- The crossing fixes the cap: the coordinate dot product is symmetric. -/
theorem orthogonalCap_comp_permTensorAction_swap :
    orthogonalCap k n ∘ₗ permTensorAction k n 2 (Equiv.swap 0 1) = orthogonalCap k n := by
  refine PiTensorProduct.ext ?_
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    permTensorAction_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod,
    orthogonalCap_tprod, Equiv.symm_swap]
  exact dotProduct_comm _ _

/-- *The relation $`s e = e`*: the crossing is absorbed by the cup on top of $`e`. -/
theorem permTensorAction_swap_mul_orthogonalCupCap :
    permTensorAction k n 2 (Equiv.swap 0 1) * orthogonalCupCap k n = orthogonalCupCap k n := by
  refine LinearMap.ext fun x => ?_
  simpa only [mul_apply_eq_comp, orthogonalCupCap_apply, LinearMap.coe_comp,
    Function.comp_apply] using
    LinearMap.congr_fun (permTensorAction_swap_comp_orthogonalCup k n) (orthogonalCap k n x)

/-- *The relation $`e s = e`*: the crossing is absorbed by the cap at the bottom of $`e`. -/
theorem orthogonalCupCap_mul_permTensorAction_swap :
    orthogonalCupCap k n * permTensorAction k n 2 (Equiv.swap 0 1) = orthogonalCupCap k n := by
  refine LinearMap.ext fun x => ?_
  simpa only [mul_apply_eq_comp, orthogonalCupCap_apply, LinearMap.coe_comp,
    Function.comp_apply] using
    congrArg (orthogonalCup k n)
      (LinearMap.congr_fun (orthogonalCap_comp_permTensorAction_swap k n) x)

end Generators

section Invariance

variable {k n}

/-- *The cap is invariant* under every matrix {lean}`A` with $`A^T \cdot A = 1`: such a matrix
preserves the coordinate dot product, which is what the cap contracts against.

{name}`TauCeti.stdOrthogonalRep_dotProduct_stdOrthogonalRep` is the same computation for an element
of the orthogonal group, but it is unavailable at this generality: the orthogonal group needs a
commutative ring. -/
theorem orthogonalCap_comp_piTensorProductMap {A : Matrix (Fin n) (Fin n) k} (hA : Aᵀ * A = 1) :
    orthogonalCap k n ∘ₗ PiTensorProduct.map (fun _ : Fin 2 => Matrix.mulVecLin A) =
      orthogonalCap k n := by
  refine PiTensorProduct.ext ?_
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    PiTensorProduct.map_tprod, orthogonalCap_tprod, Matrix.mulVecLin_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hA, Matrix.vecMul_one]

/-- *The cup is invariant* under every matrix {lean}`A` with $`A \cdot A^T = 1`. This is the other
one-sided identity: the cap consumes $`A^T \cdot A = 1` and the cup consumes $`A \cdot A^T = 1`. -/
theorem piTensorProductMap_comp_orthogonalCup {A : Matrix (Fin n) (Fin n) k} (hA : A * Aᵀ = 1) :
    PiTensorProduct.map (fun _ : Fin 2 => Matrix.mulVecLin A) ∘ₗ orthogonalCup k n =
      orthogonalCup k n := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, orthogonalCup_apply_one, map_sum]
  -- Expand each column of `A` in the standard basis and collect the coefficients.
  calc
    ∑ j : Fin n, PiTensorProduct.map (fun _ : Fin 2 => Matrix.mulVecLin A)
        (PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k))
        = ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, (A p j * A q j) •
            PiTensorProduct.tprod k ![Pi.single p (1 : k), Pi.single q (1 : k)] := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [tprod_fin_two, Matrix.piTensorProductMap_tprod_single]
    _ = ∑ p : Fin n, ∑ q : Fin n,
          ((1 : Matrix (Fin n) (Fin n) k) p q) •
            PiTensorProduct.tprod k ![Pi.single p (1 : k), Pi.single q (1 : k)] := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          -- `A * Aᵀ = 1` says exactly that row `p` dotted with row `q` is the identity entry
          have hrow : ∑ j : Fin n, A p j * A q j = (1 : Matrix (Fin n) (Fin n) k) p q := by
            rw [← hA]
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [← Finset.sum_smul, hrow]
    _ = ∑ j : Fin n, PiTensorProduct.tprod k fun _ : Fin 2 => Pi.single j (1 : k) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · rw [Matrix.one_apply_eq, one_smul]
            congr 1
            funext i
            fin_cases i <;> simp
          · intro q _ hq
            rw [Matrix.one_apply_ne (Ne.symm hq), zero_smul]
          · intro h
            exact absurd (Finset.mem_univ p) h

end Invariance

end CommSemiring

section CommRing

variable [CommRing k]

section Antisymmetric

/-- *The antisymmetrization of a tensor is killed by the cap*: the cap is unchanged by the
crossing, because the coordinate dot product is symmetric. -/
theorem sub_permTensorAction_swap_mem_ker_orthogonalCap (x : ⨂[k]^2 (Fin n → k)) :
    x - permTensorAction k n 2 (Equiv.swap 0 1) x ∈ LinearMap.ker (orthogonalCap k n) := by
  have h : orthogonalCap k n (permTensorAction k n 2 (Equiv.swap 0 1) x) =
      orthogonalCap k n x :=
    LinearMap.congr_fun (orthogonalCap_comp_permTensorAction_swap k n) x
  rw [LinearMap.mem_ker, map_sub, h, sub_self]

/-- *An antisymmetric tensor is killed by the cap.* This is the exterior square sitting inside the
kernel of the cap. Regularity of $`2` is not what identifies the antisymmetric tensors as the
$`-1`-eigenspace of the crossing — that is a matter of definition, in every characteristic — but
what turns the vanishing of the antisymmetrization into the vanishing of the contraction: the cap is
unchanged by the crossing, so it kills $`x - s \cdot x`, which is $`2 \cdot x` once
$`s \cdot x = -x`, and that says $`2 \cdot \operatorname{cap}(x) = 0`; cancelling the regular $`2`
leaves $`\operatorname{cap}(x) = 0`. So this is not the two-strand case of the downstream
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.Harmonic")}`TauCeti.mem_harmonicTensors_of_forall_swap_eq_neg`,
which inverts $`2` rather than merely cancelling it; over a ring where $`2` is regular but not
invertible — $`\mathbb{Z}`, say — only the statement here applies. -/
theorem mem_ker_orthogonalCap_of_permTensorAction_swap_eq_neg (h2 : IsRegular (2 : k))
    {x : ⨂[k]^2 (Fin n → k)} (hx : permTensorAction k n 2 (Equiv.swap 0 1) x = -x) :
    x ∈ LinearMap.ker (orthogonalCap k n) := by
  have h := sub_permTensorAction_swap_mem_ker_orthogonalCap k n x
  rw [hx, sub_neg_eq_add, ← two_smul k x, LinearMap.mem_ker, map_smul, smul_eq_mul] at h
  exact LinearMap.mem_ker.2 (h2.left.mul_left_eq_zero_iff.mp h)

end Antisymmetric

/-- The cap is invariant under the diagonal action of the orthogonal group. -/
theorem orthogonalCap_comp_tensorPower (g : Matrix.orthogonalGroup (Fin n) k) :
    orthogonalCap k n ∘ₗ (stdOrthogonalRep k n).tensorPower 2 g = orthogonalCap k n := by
  rw [Representation.tensorPower_apply]
  simpa only [stdOrthogonalRep_apply] using
    orthogonalCap_comp_piTensorProductMap ((Matrix.mem_orthogonalGroup_iff' (Fin n) k).mp g.prop)

/-- The cup is invariant under the diagonal action of the orthogonal group. -/
theorem tensorPower_comp_orthogonalCup (g : Matrix.orthogonalGroup (Fin n) k) :
    ((stdOrthogonalRep k n).tensorPower 2 g) ∘ₗ orthogonalCup k n = orthogonalCup k n := by
  rw [Representation.tensorPower_apply]
  simpa only [stdOrthogonalRep_apply] using
    piTensorProductMap_comp_orthogonalCup ((Matrix.mem_orthogonalGroup_iff (Fin n) k).mp g.prop)

/-- *The Brauer generator $`e` commutes with the orthogonal group.* This is the two-strand case
of the statement that the diagram action and the orthogonal action centralize one another. -/
theorem commute_orthogonalCupCap_tensorPower (g : Matrix.orthogonalGroup (Fin n) k) :
    Commute (orthogonalCupCap k n) ((stdOrthogonalRep k n).tensorPower 2 g) := by
  have hcap := LinearMap.congr_fun (orthogonalCap_comp_tensorPower k n g)
  have hcup := LinearMap.congr_fun (tensorPower_comp_orthogonalCup k n g)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hcap hcup
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, orthogonalCupCap_apply, orthogonalCupCap_apply,
    hcap x, hcup (orthogonalCap k n x)]

end CommRing

end TauCeti
