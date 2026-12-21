/-
  lib/acc/AccFourNo.lean — T46 shared library, P vs NP cell 4 (A3-EW), the no-instance side of the verifier with a
  fourth block (window 5 request R1, 2026-12-20 08:36): the three-block AND verifier (seeds S3, test A) is run
  together with the interpolation test repeated k = 40 (D + 1) times (seeds W4, read as k test choices by dec).
  If the three-block test rejects half of S3 whenever the table f is within B points of a low-degree P
  (hypothesis hA, which window 5 discharges with Pnp2267.orc_half and Pnp2258.hB_of_cntB), and 2 SF ≤ B |E| |H|,
  then the four-block test accepts at most half of all pairs of seeds (four_no). Proof: low_dich; on the left the
  close polynomial gives the bound B (cnt_le_B), so the first factor rejects half (and_half_l); on the right the
  repeated test rejects half of W4 (through dec, hdec), so the second factor does (and_half_r).
    cnt_le_B, and_swap_le, four_no
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowDich
import lib.acc.AccAndHalf

namespace LibAccFourNo
open DetChain LibRing LibPoly LibKumTower LibAccStrongMaj LibAccRowFail LibAccMajVote LibAccLineFit LibAccSZMulti LibAccMultiLine
open LibAccMarkov LibAccLineDecode LibAccLowParam LibAccLowClose LibAccLowDich LibAccAndHalf

theorem cnt_le_B (c L S B : Nat) (hL : 1 ≤ L) (h : c * L ≤ 2 * S) (hS : 2 * S ≤ B * L) : c ≤ B := by
  apply mul_cancel L c B hL
  have e1 : L * c = c * L := Nat.mul_comm L c
  have e2 : L * B = B * L := Nat.mul_comm L B
  rw [e1, e2]
  exact Nat.le_trans h hS

theorem and_swap_le {X Y : Type} (c : X × Y → Bool) (a : X → Bool) (l : List (X × Y)) :
    cntB (fun p => a p.1 && c p) l ≤ cntB (fun p => c p && a p.1) l := by
  apply cnt_mono
  intro p hp
  have hp' : (a p.1 && c p) = true := hp
  show (c p && a p.1) = true
  cases ha : a p.1 with
  | false => rw [ha] at hp'; exact nomatch hp'
  | true =>
    rw [ha] at hp'
    have e : (true && c p) = c p := rfl
    rw [e] at hp'
    rw [hp']; rfl

variable {R : Type} (F : FFData R)

/-- **No instance with the fourth block: the four-block test accepts at most half of the seeds.** -/
theorem four_no {X W : Type} (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (h1 : 40 * (D + 1) ≤ F.els.length) (A : X → Bool) (S3 : List X) (B : Nat)
    (hA : ∀ P : MP R m, DegLe D m P →
      cntB (fun x => !(eqF F (f x) (evM F.K m P x))) (polysL F.els m) ≤ B → 2 * cntB A S3 ≤ S3.length)
    (hSF : 2 * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) ≤
      B * (pairsL F.els (polysL F.els m)).length)
    (dec : W → List (List R × (List R × R))) (W4 : List W)
    (hW : W4.length = (choicesL F m).length ^ (40 * (D + 1)))
    (hdec : cntB (fun w => allB (accT F ts f) (dec w)) W4 ≤
      cntB (fun t => allB (accT F ts f) t) (polysL (choicesL F m) (40 * (D + 1)))) :
    2 * cntB (fun p : X × W => A p.1 && allB (accT F ts f) (dec p.2)) (pairsL W4 S3) ≤ (pairsL W4 S3).length := by
  cases low_dich F D ts hd hn f m h1 with
  | inl hl =>
    match hl with
    | ⟨P, hP, hc⟩ =>
      have hE1 : 1 ≤ F.els.length := Nat.le_trans (by
        have q : 40 * (D + 1) = (D + 1) + (39 * D + 39) := by lib_nat
        rw [q]; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le D)) (Nat.le_add_right _ _)) h1
      have hL : 1 ≤ (pairsL F.els (polysL F.els m)).length := by
        rw [len_pairsL, len_polysL]
        exact Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (pow_pos1 _ hE1 m) hE1)
      have hB := cnt_le_B _ _ _ B hL hc hSF
      have ha := hA P hP hB
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2)
        (and_swap_le (fun p : X × W => allB (accT F ts f) (dec p.2)) A (pairsL W4 S3)))
        (and_half_l (fun p : X × W => allB (accT F ts f) (dec p.2)) A W4 S3 ha)
  | inr hr =>
    have hb : 2 * cntB (fun w => allB (accT F ts f) (dec w)) W4 ≤ W4.length := by
      rw [hW]; exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hdec) hr
    exact and_half_r (fun p : X × W => A p.1) (fun w => allB (accT F ts f) (dec w)) W4 S3 hb

end LibAccFourNo

#print axioms LibAccFourNo.cnt_le_B
#print axioms LibAccFourNo.and_swap_le
#print axioms LibAccFourNo.four_no
