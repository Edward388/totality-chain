/-
  lib/acc/AccD2Fin3.lean — T46 shared library, P vs NP cell 5' (round 925a, toward W65deg with weight 3). **Finite core
  of the degree-2 bound for a pair with one weight-3 input.** d2_six3: for weights b, c, d, e, f in {1, 2, 4, 5}, if
  the third difference d3 m 3 b c vanishes at every subset sum of d, e, f, then the pair coefficient q m 3 b is 0 (no
  parity condition is needed here, unlike AccD2Fin.d2_six; work/certs/b2m3 search w3mix: the only failures have c = 3).
  Proof: the subset-sum mask is one of 11 values (AccD2Fin.allM_false), and all3S checks the 4 x 4 x 11 x 64 cases by
  decide. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccD2Fin
namespace LibAccD2Fin3
set_option autoImplicit false
open LibAccLucasCoef (hb)
open LibAccBlockRule (wt anyN any_false or_false_l or_false_r)
open LibAccD2Fin (G d3 q memb smask L11 find11 hypS badM allM allM_false memb_smask hypS_of beq_eq)

def bad3 (m b c t : Nat) : Bool := hypS m 3 b c (L11 t) 6 && q m 3 b

def all3S : Bool :=
  anyN (fun kb => anyN (fun kc => anyN (fun t => anyN (fun m => bad3 m (wt kb) (wt kc) t) 64) 11) 4) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all3S_false : all3S = false := by decide

/-- **d2_six3.** -/
theorem d2_six3 (kb kc kd ke kf m : Nat) (hb' : kb < 4) (hc : kc < 4) (hd : kd < 4) (he : ke < 4) (hf : kf < 4)
    (hm : m < 64)
    (H : ∀ r, r < 6 → memb (wt kd) (wt ke) (wt kf) r = true → d3 m 3 (wt kb) (wt kc) r = false) :
    q m 3 (wt kb) = false := by
  have bm := any_false _ 4 (any_false _ 4 (any_false _ 4 allM_false kd hd) ke he) kf hf
  unfold badM at bm
  have b12 := or_false_l bm
  have b1 := or_false_l b12
  have b2 := or_false_r b12
  let S := smask (wt kd) (wt ke) (wt kf)
  let t := find11 S
  have eS : L11 t = S := by
    have := b1; revert this
    show (!(Nat.beq (L11 t) S)) = false → L11 t = S
    intro h; cases e : Nat.beq (L11 t) S
    · rw [e] at h; exact absurd h (fun x => Bool.noConfusion x)
    · exact beq_eq e
  have ht : t < 11 := by
    have := b2; revert this
    show (!Nat.blt t 11) = false → t < 11
    intro h; cases e : Nat.blt t 11
    · rw [e] at h; exact absurd h (fun x => Bool.noConfusion x)
    · exact Nat.le_of_ble_eq_true e
  have hyp : hypS m 3 (wt kb) (wt kc) (L11 t) 6 = true := by
    rw [eS]
    exact hypS_of m _ _ _ S 6 (fun r hr hbr => H r hr ((memb_smask _ _ _ r hr).symm.trans hbr))
  have bs := any_false _ 64 (any_false _ 11 (any_false _ 4 (any_false _ 4 all3S_false kb hb') kc hc) t ht) m hm
  unfold bad3 at bs
  rw [hyp] at bs
  exact bs

end LibAccD2Fin3

#print axioms LibAccD2Fin3.bad3
#print axioms LibAccD2Fin3.all3S
#print axioms LibAccD2Fin3.all3S_false
#print axioms LibAccD2Fin3.d2_six3
