/-
  ym/CrossRat — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the flux ratio as a product of a cross ratio and the ratio of one twist.
  Z0, Zp, Zq, Z2 are the partition functions of one box without flux, with the flux of the plane (1,2), of (0,3), and of both.
  Z2/Zp = X · (Zq/Z0) with the cross ratio X = Z2 Z0 / (Zp Zq).  All inequalities are meant in the limit of the order of truncation.
    XL, QL       X ≥ x and Zq/Z0 ≥ a, written without division
    split        **X ≥ x and Zq/Z0 ≥ a give Z2/Zp ≥ x a**, on every box with sides at least 2
    back         conversely Z2/Zp ≥ c gives X ≥ c when Zq ≤ Z0;  q_le: Zq ≤ Z0 when the side 3 is even
    sym_eq       on the symmetric boxes Zp = Zq, so there X = Z2 Z0 / Zq²
    two_cells    **the cells for X and for Zq/Z0 on the symmetric boxes, with LinkCell, give OneCell**
  Why the splitting: X compares the two fluxes with each other, while the ratio of one twist has classical action 0.  In a Gaussian
  abelian model the two fluxes are independent and X = 1 (an estimate, not used here), so X measures only the non-abelian effect.
  Status: XCell, QCell and LinkCell are not proved here.  Lean 4 core only, no axioms.
-/
import ym.GainBox
import ym.RatLow

namespace CrossRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open YMChain (Pos)
open GainBox (Fl LinkCell qb qb_big)

/-- the product of two sequences -/
def ml (a b : Sq) : Sq := fun m => ratR.mul (a m) (b m)

/-- the cross ratio of the box s is at least x -/
def XL (s : St) (g x : Q) : Prop := Le (cm x (ml (PF s Fp (b2 g)) (PF s Fq (b2 g)))) (ml (PF s F2 (b2 g)) (PF s F0 (b2 g)))

/-- the ratio of one twist is at least a -/
def QL (s : St) (g a : Q) : Prop := Le (cm a (PF s F0 (b2 g))) (PF s Fq (b2 g))

/-- **the product of the two ratios** -/
theorem split (s : St) (hs : Big s) (g : Q) (hg : ratO.le ratR.zero g) (x a : Q) (hx : ratO.le ratR.zero x) (h : XL s g x) (k : QL s g a) :
    Le (cm (ratR.mul x a) (PF s Fp (b2 g))) (PF s F2 (b2 g)) := by
  have p := pf_nb s hs Fp (b2 g) (b2_nn g hg)
  have k1 := cm_le x hx _ _ (le_mul _ _ (PF s Fp (b2 g)) p.bd p.nn k)
  have t := le_tran _ _ _ k1 h
  refine le_cancel _ _ (PF s F0 (b2 g)) ratR.one one_pos (fun m => zn_low s hs (TwistBox.sg F0) (b2 g) m) (le_cg _ _ _ _ (fun m => ?_) (fun m => ratR.mul_comm _ _) t)
  show ratR.mul x (ratR.mul (PF s Fp (b2 g) m) (ratR.mul a (PF s F0 (b2 g) m))) = ratR.mul (PF s F0 (b2 g) m) (ratR.mul (ratR.mul x a) (PF s Fp (b2 g) m))
  lib_ring

/-- **the flux ratio is a lower bound of the cross ratio** -/
theorem back (s : St) (hs : Big s) (g : Q) (hg : ratO.le ratR.zero g) (c : Q) (hc : ratO.le ratR.zero c) (q : Le (PF s Fq (b2 g)) (PF s F0 (b2 g)))
    (h : Le (cm c (PF s Fp (b2 g))) (PF s F2 (b2 g))) : XL s g c := by
  have p := pf_nb s hs Fp (b2 g) (b2_nn g hg)
  have z := pf_nb s hs F0 (b2 g) (b2_nn g hg)
  have t1 := cm_le c hc _ _ (le_mul _ _ (PF s Fp (b2 g)) p.bd p.nn q)
  have t2 := le_mul _ _ (PF s F0 (b2 g)) z.bd z.nn h
  refine le_tran _ _ _ t1 (le_cg _ _ _ _ (fun m => ?_) (fun m => ratR.mul_comm _ _) t2)
  show ratR.mul (PF s F0 (b2 g) m) (ratR.mul c (PF s Fp (b2 g) m)) = ratR.mul c (ratR.mul (PF s Fp (b2 g) m) (PF s F0 (b2 g) m))
  lib_ring

/-- one twist does not raise the partition function -/
theorem q_le (g : Q) (hg : ratO.le ratR.zero g) (a b c r : Nat) : Le (PF (a, b, c, hd r) Fq (b2 g)) (PF (a, b, c, hd r) F0 (b2 g)) := pq_le g hg (a, b, c) r

/-- the symmetric boxes have even sides -/
theorem even_q (k : Nat) (hk : 1 ≤ k) : ∃ r, 2 ^ k = hd r := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ j =>
    obtain ⟨n, e⟩ := RatLow.pw_suc j
    refine ⟨n, ?_⟩
    show 2 ^ j * 2 = n + n + 1 + 1
    rw [e]
    lib_nat

theorem back_sym (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) (c : Q) (hc : ratO.le ratR.zero c) (h : Fl qb g k c) : XL (qb k) g c := by
  refine back (qb k) (qb_big k hk) g hg c hc ?_ h
  obtain ⟨r, e⟩ := even_q k hk
  have q := q_le g hg (2 ^ k) (2 ^ k) (2 ^ k) r
  rw [← e] at q
  exact q

/-- on the symmetric boxes the two single twists have the same partition function -/
theorem sym_eq (k : Nat) (β : Q) (m : Nat) : PF (qb k) Fp β m = PF (qb k) Fq β m := swA_p (qb k) β m

/-- the cross ratio is at least x on all large symmetric boxes, at every coupling (open) -/
def XCell (x : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k, k0 ≤ k → XL (qb k) g x
/-- the ratio of one twist is at least a on all large symmetric boxes, at every coupling (open) -/
def QCell (a : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k, k0 ≤ k → QL (qb k) g a

theorem flux_of (x a g : Q) (hx : ratO.le ratR.zero x) (hg : ratO.le ratR.zero g) (X : XCell x) (A : QCell a) : ∃ k0, ∀ k, k0 ≤ k → Fl qb g k (ratR.mul x a) := by
  obtain ⟨k1, h1⟩ := X g hg
  obtain ⟨k2, h2⟩ := A g hg
  refine ⟨k1 + k2 + 1, fun k hk => split (qb k) (qb_big k (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk)) g hg x a hx (h1 k ?_) (h2 k ?_)⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right k1 k2) (Nat.le_succ _)) hk
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left k2 k1) (Nat.le_succ _)) hk

/-- **the two cells and the link** -/
theorem two_cells (x a : Q) (hx : ratO.le ratR.zero x) (X : XCell x) (A : QCell a) (H : LinkCell qb (ratR.mul x a)) : OneCell := fun g hg => by
  obtain ⟨k0, f⟩ := flux_of x a g hx hg X A
  obtain ⟨k1, h⟩ := H g hg
  exact h (k0 + k1) (Nat.le_add_left k1 k0) (f (k0 + k1) (Nat.le_add_right k0 k1))

end CrossRat

#print axioms CrossRat.split
#print axioms CrossRat.back
#print axioms CrossRat.q_le
#print axioms CrossRat.back_sym
#print axioms CrossRat.sym_eq
#print axioms CrossRat.flux_of
#print axioms CrossRat.two_cells
