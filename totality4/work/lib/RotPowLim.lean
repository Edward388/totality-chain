/-
  lib/RotPowLim.lean — T46 shared library: the rotation algebra c I + s X (lib/HalfAngleAlg) on pairs of Cauchy
  sequences, up to ≈ (agent3 T45C-b5c: an angle as eight copies of its third half angle).
    pc_mul        Cauchy pairs are closed under the precision-wise product
    peq_mul       p ≈ p', q ≈ q' (p, q' Cauchy) ⇒ p q ≈ p' q'
    pc_pow, peq_pow
    pow8_lim      q1² ≈ p, q2² ≈ q1, q3² ≈ q2 (Cauchy) ⇒ q3^8 ≈ p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyMul
import lib.CReal
import lib.HalfAngleAlg

namespace LibRotPowLim
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibHalfAngleAlg

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- Both components Cauchy. -/
def PC (p : Nat → R × R) : Prop := Cauchy K P (fun n => (p n).1) ∧ Cauchy K P (fun n => (p n).2)

/-- Componentwise ≈. -/
def PEq (p q : Nat → R × R) : Prop :=
  Eqv K P (fun n => (p n).1) (fun n => (q n).1) ∧ Eqv K P (fun n => (p n).2) (fun n => (q n).2)

/-- Precision-wise product. -/
def pmul (p q : Nat → R × R) : Nat → R × R := fun n => rmul K (p n) (q n)

def ppow (p : Nat → R × R) (k : Nat) : Nat → R × R := fun n => rpow K (p n) k

theorem peq_refl (p : Nat → R × R) : PEq K P p p := ⟨eqv_refl K P _, eqv_refl K P _⟩

include F in
theorem peq_trans {p q r : Nat → R × R} (h1 : PEq K P p q) (h2 : PEq K P q r) : PEq K P p r :=
  ⟨eqv_trans K P F h1.1 h2.1, eqv_trans K P F h1.2 h2.2⟩

theorem peq_of_pt {p q : Nat → R × R} (h : ∀ n, p n = q n) : PEq K P p q :=
  ⟨eqv_of_pt K P (fun n => by rw [h n]), eqv_of_pt K P (fun n => by rw [h n])⟩

include F h10 in
theorem pc_mul {p q : Nat → R × R} (hp : PC K P p) (hq : PC K P q) : PC K P (pmul K p q) :=
  ⟨cauchy_add K P F (cauchy_mul K P F h10 hp.1 hq.1) (cauchy_neg K P (cauchy_mul K P F h10 hp.2 hq.2)),
   cauchy_add K P F (cauchy_mul K P F h10 hp.1 hq.2) (cauchy_mul K P F h10 hp.2 hq.1)⟩

include F h10 in
theorem peq_mul {p p' q q' : Nat → R × R} (hp : PC K P p) (hq' : PC K P q') (ep : PEq K P p p') (eq : PEq K P q q') :
    PEq K P (pmul K p q) (pmul K p' q') :=
  ⟨eqv_add K P F (eqv_mul K P F h10 hp.1 hq'.1 ep.1 eq.1)
      (eqv_neg K P (eqv_mul K P F h10 hp.2 hq'.2 ep.2 eq.2)),
   eqv_add K P F (eqv_mul K P F h10 hp.1 hq'.2 ep.1 eq.2) (eqv_mul K P F h10 hp.2 hq'.1 ep.2 eq.1)⟩

theorem pc_one : PC K P (fun _ => rone K) := ⟨cauchy_const K P K.one, cauchy_const K P K.zero⟩

include F h10 in
theorem pc_pow {p : Nat → R × R} (hp : PC K P p) : ∀ k, PC K P (ppow K p k)
  | 0 => pc_one K P
  | k + 1 => pc_mul K P F h10 (pc_pow hp k) hp

include F h10 in
theorem peq_pow {p p' : Nat → R × R} (hp : PC K P p) (hp' : PC K P p') (e : PEq K P p p') :
    ∀ k, PEq K P (ppow K p k) (ppow K p' k)
  | 0 => peq_refl K P _
  | k + 1 => peq_mul K P F h10 (pc_pow K P F h10 hp k) hp' (peq_pow hp hp' e k) e

include F h10 in
theorem pow_sq {q p : Nat → R × R} (hq : PC K P q) (hp : PC K P p) (e : PEq K P (pmul K q q) p) (k : Nat) :
    PEq K P (ppow K q (k + k)) (ppow K p k) :=
  peq_trans K P F (peq_of_pt K P (fun n => rpow_double K (rfl : rmul K (q n) (q n) = rmul K (q n) (q n)) k))
    (peq_pow K P F h10 (pc_mul K P F h10 hq hq) hp e k)

include F h10 in
/-- **Eighth power of the third half angle.** -/
theorem pow8_lim {p q1 q2 q3 : Nat → R × R} (hp : PC K P p) (h1 : PC K P q1) (h2 : PC K P q2) (h3 : PC K P q3)
    (e1 : PEq K P (pmul K q1 q1) p) (e2 : PEq K P (pmul K q2 q2) q1) (e3 : PEq K P (pmul K q3 q3) q2) :
    PEq K P (ppow K q3 8) (ppow K p 1) :=
  peq_trans K P F (pow_sq K P F h10 h3 h2 e3 4)
    (peq_trans K P F (pow_sq K P F h10 h2 h1 e2 2) (pow_sq K P F h10 h1 hp e1 1))

end LibRotPowLim

#print axioms LibRotPowLim.pc_mul
#print axioms LibRotPowLim.peq_mul
#print axioms LibRotPowLim.pc_pow
#print axioms LibRotPowLim.peq_pow
#print axioms LibRotPowLim.pow_sq
#print axioms LibRotPowLim.pow8_lim

#print axioms LibRotPowLim.peq_refl
#print axioms LibRotPowLim.peq_trans
#print axioms LibRotPowLim.peq_of_pt
#print axioms LibRotPowLim.pc_one
