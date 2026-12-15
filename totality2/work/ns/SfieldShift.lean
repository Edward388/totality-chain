/-
  ns/SfieldShift.lean — T37 goal NS-CN1c-9e4j (3c) (splitting s(c) along the half-box list): the sum
  s(c) = sum_{i < m + n} c_i E_i is the sum of its first m terms and the shifted sum of the remaining n, and for the
  basis ns/HalfE.bE on a list h :: t the shifted family is bE t, so
    s_{h :: t}(c)(k) = (first four terms at h)(k) + s_t(c o (4 + ·))(k).
  This is the induction step for the Gram and Bessel sums over the half box.
    vadd_assoc, vadd_vz   vector addition
    sfield_shift          s over m + n terms = first m + shifted n
    add_comm4             4 + i = i + 4 (by hand)
    bE_shift              bE (h :: t) (4 + i) = bE t i
    sfield_cons           the statement for bE
  Lean 4 core plus ns/HalfE, ns/Nonlin2E. Proofs by hand.
-/
import ns.HalfE
import ns.Nonlin2E

namespace SfieldShift
open LibRat LibRing GalerkinQ DualSum HalfE

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cadd_assoc (a b c : Cx) : cadd (cadd a b) c = cadd a (cadd b c) := by
  have e : ∀ x y z : Q, A (A x y) z = A x (A y z) := fun x y z => by lib_ring
  show (⟨A (A a.re b.re) c.re, A (A a.im b.im) c.im⟩ : Cx) = ⟨A a.re (A b.re c.re), A a.im (A b.im c.im)⟩
  rw [e, e]

theorem vadd_assoc (a b c : V) : vadd (vadd a b) c = vadd a (vadd b c) := by
  show (⟨cadd (cadd a.x b.x) c.x, cadd (cadd a.y b.y) c.y, cadd (cadd a.z b.z) c.z⟩ : V)
    = ⟨cadd a.x (cadd b.x c.x), cadd a.y (cadd b.y c.y), cadd a.z (cadd b.z c.z)⟩
  rw [cadd_assoc, cadd_assoc, cadd_assoc]

theorem vadd_vz (a : V) : vadd a vz = a := by
  have e : ∀ x : Q, A x ratR.zero = x := fun x => by lib_ring
  show (⟨⟨A a.x.re ratR.zero, A a.x.im ratR.zero⟩, ⟨A a.y.re ratR.zero, A a.y.im ratR.zero⟩,
      ⟨A a.z.re ratR.zero, A a.z.im ratR.zero⟩⟩ : V) = ⟨⟨a.x.re, a.x.im⟩, ⟨a.y.re, a.y.im⟩, ⟨a.z.re, a.z.im⟩⟩
  rw [e, e, e, e, e, e]

/-- **s over m + n terms = the first m terms + the shifted last n.** -/
theorem sfield_shift (E : Nat → K3 → V) (c : Nat → Q) (m : Nat) (k : K3) : ∀ n : Nat,
    sfield E c (m + n) k = vadd (sfield E c m k) (sfield (fun i => E (m + i)) (fun i => c (m + i)) n k)
  | 0 => (vadd_vz _).symm
  | n + 1 => by
    show vadd (sfield E c (m + n) k) (vsc (c (m + n)) (E (m + n) k))
      = vadd (sfield E c m k) (vadd (sfield (fun i => E (m + i)) (fun i => c (m + i)) n k) (vsc (c (m + n)) (E (m + n) k)))
    rw [sfield_shift E c m k n, vadd_assoc]

theorem add_comm4 : ∀ i : Nat, 4 + i = i + 4
  | 0 => rfl
  | i + 1 => congrArg Nat.succ (add_comm4 i)

theorem bE_shift (h : K3) (t : List K3) (i : Nat) : bE (h :: t) (4 + i) = bE t i := by
  rw [add_comm4 i]
  rfl

/-- **s on h :: t splits as the four terms at h plus s on t with the shifted coefficients.** -/
theorem sfield_cons (h : K3) (t : List K3) (c : Nat → Q) (n : Nat) (k : K3) :
    sfield (bE (h :: t)) c (4 + n) k
      = vadd (sfield (bE (h :: t)) c 4 k) (sfield (bE t) (fun i => c (4 + i)) n k) := by
  rw [sfield_shift (bE (h :: t)) c 4 k n]
  rw [Nonlin2E.sfield_congr (fun i => bE (h :: t) (4 + i)) (bE t) (fun i => c (4 + i))
    (fun i k' => congrFun (bE_shift h t i) k') n k]

end SfieldShift

#print axioms SfieldShift.cadd_assoc
#print axioms SfieldShift.vadd_assoc
#print axioms SfieldShift.vadd_vz
#print axioms SfieldShift.sfield_shift
#print axioms SfieldShift.add_comm4
#print axioms SfieldShift.bE_shift
#print axioms SfieldShift.sfield_cons
