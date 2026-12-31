/-
  lib/ChebSim.lean — T46 shared library (G1073): Chebyshev's sum inequality for similarly ordered pairs.

  Lists l of pairs (a_i, b_i) in a commutative ring:
    sa, sb, sab        Σ a_i, Σ b_i, Σ a_i b_i
    cs_id              n Σ a_ib_i − Σa Σb = Σ_{i<j} (a_i − a_j)(b_i − b_j)
  Ordered commutative ring (YMChain.ORing):
    Sim l              every two pairs are similarly ordered: (a − a')(b − b') ≥ 0
    cheb_sim           Sim l ⇒ (Σ a)(Σ b) ≤ n Σ a b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC

namespace LibChebSim
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R)

def sa : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add p.1 (sa l)
def sb : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add p.2 (sb l)
def sab : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul p.1 p.2) (sab l)

def pi (p : R × R) : List (R × R) → R
  | [] => K.zero
  | q :: l => K.add (K.mul (sub K p.1 q.1) (sub K p.2 q.2)) (pi p l)
def pd : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (pi K p l) (pd l)

theorem pi_eq (p : R × R) : ∀ l : List (R × R), pi K p l
    = K.add (K.add (K.add (K.mul (castN K l.length) (K.mul p.1 p.2)) (K.neg (K.mul p.1 (sb K l)))) (K.neg (K.mul p.2 (sa K l)))) (sab K l)
  | [] => by
    show K.zero = K.add (K.add (K.add (K.mul K.zero (K.mul p.1 p.2)) (K.neg (K.mul p.1 K.zero))) (K.neg (K.mul p.2 K.zero))) K.zero
    lib_ring
  | q :: l => by
    show K.add (K.mul (sub K p.1 q.1) (sub K p.2 q.2)) (pi K p l)
      = K.add (K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul p.1 p.2)) (K.neg (K.mul p.1 (K.add q.2 (sb K l)))))
          (K.neg (K.mul p.2 (K.add q.1 (sa K l))))) (K.add (K.mul q.1 q.2) (sab K l))
    rw [pi_eq p l]; lib_ring

theorem cs_id : ∀ l : List (R × R), K.add (K.mul (castN K l.length) (sab K l)) (K.neg (K.mul (sa K l) (sb K l))) = pd K l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | p :: l => by
    show K.add (K.mul (K.add K.one (castN K l.length)) (K.add (K.mul p.1 p.2) (sab K l))) (K.neg (K.mul (K.add p.1 (sa K l)) (K.add p.2 (sb K l))))
      = K.add (pi K p l) (pd K l)
    rw [← cs_id l, pi_eq]; lib_ring

variable (O : ORing K)

def Sim (l : List (R × R)) : Prop := ∀ p q, p ∈ l → q ∈ l → O.le K.zero (K.mul (sub K p.1 q.1) (sub K p.2 q.2))

theorem nn_add0 {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem pi_nonneg (p : R × R) : ∀ l : List (R × R), (∀ q, q ∈ l → O.le K.zero (K.mul (sub K p.1 q.1) (sub K p.2 q.2))) →
    O.le K.zero (pi K p l)
  | [], _ => O.le_refl _
  | q :: l, h => nn_add0 K O (h q (List.Mem.head _)) (pi_nonneg p l (fun r hr => h r (List.Mem.tail _ hr)))

theorem pd_nonneg : ∀ l : List (R × R), Sim K O l → O.le K.zero (pd K l)
  | [], _ => O.le_refl _
  | p :: l, h => nn_add0 K O (pi_nonneg K O p l (fun q hq => h p q (List.Mem.head _) (List.Mem.tail _ hq)))
      (pd_nonneg l (fun a b ha hb => h a b (List.Mem.tail _ ha) (List.Mem.tail _ hb)))

/-- **Chebyshev's sum inequality**: (Σa)(Σb) ≤ n Σab for similarly ordered pairs. -/
theorem cheb_sim (l : List (R × R)) (h : Sim K O l) : O.le (K.mul (sa K l) (sb K l)) (K.mul (castN K l.length) (sab K l)) := by
  have hd := pd_nonneg K O l h
  rw [← cs_id] at hd
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ hd (O.le_refl (K.mul (sa K l) (sb K l))))

end LibChebSim

#print axioms LibChebSim.cs_id
#print axioms LibChebSim.cheb_sim

#print axioms LibChebSim.pi_eq
#print axioms LibChebSim.nn_add0
#print axioms LibChebSim.pi_nonneg
#print axioms LibChebSim.pd_nonneg
