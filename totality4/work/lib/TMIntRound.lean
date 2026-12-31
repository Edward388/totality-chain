/-
  lib/TMIntRound.lean — T46 shared library, cycle 96: integer fixed-point rounding (truncation toward 0 to multiples of 2^k).

    rndI q c          truncation toward 0 to a multiple of q > 0 (computable): |c − rndI q c| = |c| mod q < q
    close_rndI        |c − rndI q c| ≤ q
    rep_round_int     rounding in the integer Taylor model: (p, r) ⇒ (map (rndI q) p, r + Σ q wⁱ)
    tests: rndI 8 (−29) = −24, rndI 8 29 = 24 (decide)
  (Writing values as integer / 2^P, q = 2^k lowers the precision by k bits; "outward rounded to dyadics" of agent3's plan.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TMRound
import lib.TMInt
import lib.PrimGen

namespace LibTMIR
open DetChain LibRing LibCS LibGron LibCauchy LibInt LibIntOrder LibTM LibMod

def rndI (q : Nat) : Int → Int
  | .ofNat a => Int.ofNat (dv q a * q)
  | .negSucc a => -Int.ofNat (dv q (a + 1) * q)

theorem le_nat_close {e : Nat} {x : Int} (h1 : intPos.nn (Int.ofNat e + -x)) (h2 : intPos.nn (Int.ofNat e + x)) :
    Close intR intPos (Int.ofNat e) x 0 := fold_close intR intPos h1 h2

/-- **|c − rndI q c| ≤ q.** -/
theorem close_rndI {q : Nat} (hq : 0 < q) (c : Int) : Close intR intPos (Int.ofNat q) (c + -rndI q c) 0 := by
  cases c with
  | ofNat a =>
    show Close intR intPos (Int.ofNat q) (Int.ofNat a + -Int.ofNat (dv q a * q)) 0
    have hs := spec q a
    have hr := md_lt hq a
    generalize dv q a = D at hs ⊢
    generalize md q a = M at hs hr
    subst hs
    obtain ⟨d, hd⟩ := LibPrimGen.ex_add hr
    apply le_nat_close
    · exact ⟨d + 1, by rw [hd]; lib_int⟩
    · exact ⟨q + M, by lib_int⟩
  | negSucc a =>
    show Close intR intPos (Int.ofNat q) (Int.negSucc a + -(-Int.ofNat (dv q (a + 1) * q))) 0
    rw [show Int.negSucc a = -Int.ofNat (a + 1) from rfl]
    generalize a + 1 = A
    have hs := spec q A
    have hr := md_lt hq A
    generalize dv q A = D at hs ⊢
    generalize md q A = M at hs hr
    subst hs
    obtain ⟨d, hd⟩ := LibPrimGen.ex_add hr
    apply le_nat_close
    · exact ⟨q + M, by lib_int⟩
    · exact ⟨d + 1, by rw [hd]; lib_int⟩

/-- **Rounding of the integer model.** -/
theorem rep_round_int {f : Int → Int} {p : List Int} {r w : Int} {q : Nat} (hq : 0 < q) (hw : intPos.nn w)
    (hf : Rep intR intPos f p r w) :
    Rep intR intPos f (p.map (rndI q)) (r + LibPoly.ev intR (p.map (fun _ => Int.ofNat q)) w) w :=
  LibTMR.rep_round intR intPos int_total (rndI q) hw ⟨q, rfl⟩ (close_rndI hq) hf

example : rndI 8 (-29) = -24 := by decide
example : rndI 8 29 = 24 := by decide

end LibTMIR

#print axioms LibTMIR.close_rndI
#print axioms LibTMIR.rep_round_int

#print axioms LibTMIR.le_nat_close
