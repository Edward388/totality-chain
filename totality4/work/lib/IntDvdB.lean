/-
  lib/IntDvdB.lean — T46 shared library: a Boolean test for divisibility of integers by a positive natural number,
  through the axiom-free remainder LibMod.md on |e| (the core Int.emod lemmas use propext).
    idvB n e          Nat.beq (md n |e|) 0
    idvB_sound        idvB n e = true ⇒ ∃ k, e = n k
    idvB_complete     (∃ k, e = n k) ⇒ idvB n e = true          (n ≥ 1)
    idvB_false        idvB n e = false ⇒ ¬ ∃ k, e = n k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Gamma0
import lib.ModN

namespace LibIntDvdB
open DetChain LibRing LibMod LibGamma0

abbrev Z : CRing Int := LibInt.intR

def idvB (n : Nat) (e : Int) : Bool := Nat.beq (md n e.natAbs) 0

theorem idvB_sound (n : Nat) (e : Int) (h : idvB n e = true) : dv Z (n : Int) e := by
  obtain ⟨c, hc⟩ := dvd_of_md_zero (beq_true h)
  cases Int.natAbs_eq e with
  | inl he =>
    refine ⟨(c : Int), ?_⟩
    rw [he, hc, Int.natCast_mul]; rfl
  | inr he =>
    refine ⟨Z.neg (c : Int), ?_⟩
    rw [he, hc, Int.natCast_mul]
    show Z.neg (Z.mul (n : Int) (c : Int)) = Z.mul (n : Int) (Z.neg (c : Int))
    lib_ring

theorem idvB_complete (n : Nat) (hn : 0 < n) (e : Int) (h : dv Z (n : Int) e) : idvB n e = true := by
  obtain ⟨k, hk⟩ := h
  have hd : n ∣ e.natAbs := ⟨k.natAbs, by
    rw [hk]; show ((n : Int) * k).natAbs = _
    rw [LibNormPiA.natAbs_mul, Int.natAbs_natCast]⟩
  show Nat.beq (md n e.natAbs) 0 = true
  rw [md_zero_of_dvd hn hd]; rfl

theorem idvB_false (n : Nat) (hn : 0 < n) (e : Int) (h : idvB n e = false) : ¬ dv Z (n : Int) e := fun hd => by
  rw [idvB_complete n hn e hd] at h
  exact Bool.noConfusion h

end LibIntDvdB

#print axioms LibIntDvdB.idvB_sound
#print axioms LibIntDvdB.idvB_complete
#print axioms LibIntDvdB.idvB_false
