/-
  lib/acc/AccWires2Q.lean — T46 shared library, P vs NP cell 5' (round 863). **Quadratic wire bound for degree-2
  targets (0/1 weights).** A depth-2 circuit XORing MOD_6 counting gates y -> Fm (fm g) (|y and S_g| mod 6) with pairwise
  different gate sets computing a target T whose F2 coefficients vanish on every list of at least 3 positions (hbig) has
  at least (number of pairs in Qc) / 22 wires, for any set Qc of ordered pairs x != y on which the pair coefficient of T
  is 1 (wires2Q). For the AND of the two half parities (AccPandCoef.pandF) with Qc = cross pairs x < h <= y: the number
  of cross pairs is at most 22 W (pand_wires), and it equals h (n - h) (cross_count, stated as count + h h = h n), so
  h (n - h) <= 22 W: about n^2 / 88 wires for h = n / 2. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateWinQ
namespace LibAccWires2Q
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccHashSum (gsum_add)
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd subXL)
open LibAccMod3Gates (sz)
open LibAccSubPeriod (Fm affine)
open LibAccB2Wires43 (nonaff_of)
open LibAccAsgBound (aG)
open LibAccCharge (Y charge)
open LibAccGateWin (Pe Wt blt_of)
open LibAccQuadPartner (pair_twoQ)
open LibAccPartQ (aGQ partQ aGQ_le gsum_mono)
open LibAccGateWinQ (gate_winQ)
open LibAccPandCoef (pandF pand_big pand_pair)

/-- **Quadratic wire bound for a degree-2 target.** -/
theorem wires2Q (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) (T : (Nat → Bool) → Bool)
    (hbig : ∀ L : List Nat, nd L = true → 3 ≤ L.length → (∀ j, memB L j = true → j < n) → ∀ x, subXL L T x = false)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm g) (cntS (S g) y n)) r y = T y)
    (hfm : ∀ g, g < r → fm g < 64)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j)
    (Qc : Nat → Nat → Bool) (hQ : ∀ x y, Qc x y = true → x ≠ y)
    (hpq : ∀ x y, x < n → y < n → Qc x y = true → subXL [x, y] T (fun _ => false) = true) :
    gsum (fun x => gsum (fun y => ind (Qc x y)) n) n ≤ 22 * gsum (fun g => sz (S g) n) r := by
  have hp := partQ n r Qc (Pe n S fm) (Wt n S) (fun x y hx hy hq => by
    obtain ⟨g, hg, h1, h2, h3⟩ := pair_twoQ n r S (fun g => Fm (fm g)) T hC x y hx hy (hQ x y hq) (hpq x y hx hy hq)
    have na : affine (fm g) = false := nonaff_of (fm g) 0 h3
    refine ⟨g, hg, ?_⟩
    show ((!affine (fm g) && (S g x && Nat.blt x n)) && (S g y && Nat.blt y n)) = true
    rw [na, h1, h2, blt_of hx, blt_of hy]; rfl)
  rw [hp]
  let f : Nat → Nat → Nat := fun g G => LibMod.dv (sz (S G) n + 1) (6 * Y n r (Pe n S fm) (Wt n S) g (S G))
  have s0 : gsum (fun g => aGQ n r Qc (Pe n S fm) (Wt n S) g) r ≤ gsum (fun g => aG n r (Pe n S fm) (Wt n S) g) r :=
    gsum_mono _ _ (fun g => aGQ_le n r Qc (Pe n S fm) (Wt n S) g hQ) r
  have s1 : gsum (fun g => aG n r (Pe n S fm) (Wt n S) g) r
      ≤ gsum (fun g => gsum (fun G => f g G) r + 16 * sz (S g) n) r :=
    gsum_le _ _ r (fun g hg => gate_winQ n r S fm T hbig hC hfm hdist g hg)
  have s2 : gsum (fun g => gsum (fun G => f g G) r + 16 * sz (S g) n) r
      = gsum (fun g => gsum (fun G => f g G) r) r + 16 * gsum (fun g => sz (S g) n) r := by
    rw [gsum_add, gsum_mul]
  have s3 : gsum (fun g => gsum (fun G => f g G) r) r ≤ 6 * gsum (fun g => sz (S g) n) r :=
    charge n r (Pe n S fm) (Wt n S) S (fun _ => r) (fun _ i => i) (fun _ i _ hi => hi) (fun _ i j _ _ _ e => e)
  have e : 22 * gsum (fun g => sz (S g) n) r = 6 * gsum (fun g => sz (S g) n) r + 16 * gsum (fun g => sz (S g) n) r := by
    generalize gsum (fun g => sz (S g) n) r = W; lib_nat
  refine Nat.le_trans s0 (Nat.le_trans s1 ?_)
  rw [s2, e]
  exact Nat.add_le_add_right s3 _

/-- Cross pairs: x in the first h positions, y not. -/
def cross (h : Nat) (x y : Nat) : Bool := Nat.blt x h && !Nat.blt y h

/-- **Wires for the AND of the two half parities.** -/
theorem pand_wires (n h r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm g) (cntS (S g) y n)) r y = pandF n h y)
    (hfm : ∀ g, g < r → fm g < 64)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j) :
    gsum (fun x => gsum (fun y => ind (cross h x y)) n) n ≤ 22 * gsum (fun g => sz (S g) n) r := by
  have cr : ∀ x y, cross h x y = true → x < h ∧ h ≤ y := fun x y hc => by
    have hc' : (Nat.blt x h && !Nat.blt y h) = true := hc
    cases a : Nat.blt x h
    · rw [a] at hc'; exact Bool.noConfusion hc'
    · rw [a, Bool.true_and] at hc'
      refine ⟨Nat.le_of_ble_eq_true a, ?_⟩
      cases b : Nat.blt y h
      · cases Nat.lt_or_ge y h with
        | inl l => rw [show Nat.blt y h = true from Nat.ble_eq_true_of_le l] at b; exact Bool.noConfusion b
        | inr g => exact g
      · rw [b] at hc'; exact Bool.noConfusion hc'
  refine wires2Q n r S fm (pandF n h) (fun L hnd hl hm x => pand_big n h L hnd hl hm x) hC hfm hdist (cross h)
    (fun x y hc e => ?_) (fun x y _ hy hc => pand_pair n h x y (cr x y hc).1 (cr x y hc).2 hy)
  have q := cr x y hc
  rw [e] at q
  exact absurd (Nat.lt_of_lt_of_le q.1 q.2) (Nat.lt_irrefl y)

theorem add_rc (a b : Nat) : ∀ m, a + m = b + m → a = b
  | 0, h => h
  | m + 1, h => add_rc a b m (Nat.succ.inj h)

theorem cnt_ge (h : Nat) : ∀ n, h ≤ n → gsum (fun y => ind (!Nat.blt y h)) n + h = n
  | 0, hh => by rw [Nat.le_zero.mp hh]; rfl
  | n + 1, hh => by
    show gsum (fun y => ind (!Nat.blt y h)) n + ind (!Nat.blt n h) + h = n + 1
    match Nat.eq_or_lt_of_le hh with
    | .inl e =>
      have z : ∀ m, m ≤ h → gsum (fun y => ind (!Nat.blt y h)) m = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          show gsum (fun y => ind (!Nat.blt y h)) m + ind (!Nat.blt m h) = 0
          rw [ih (Nat.le_of_succ_le hm), show Nat.blt m h = true from Nat.ble_eq_true_of_le hm]; rfl
      rw [z n (by rw [e]; exact Nat.le_succ n), ← e]
      have hb : Nat.blt n (n + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl _)
      rw [e, hb]
      show 0 + 0 + (n + 1) = n + 1
      rw [Nat.zero_add]
    | .inr l =>
      have hn : h ≤ n := Nat.le_of_lt_succ l
      have hb : Nat.blt n h = false := by
        cases b : Nat.blt n h
        · rfl
        · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true b) hn) (Nat.lt_irrefl n)
      rw [hb]
      show gsum (fun y => ind (!Nat.blt y h)) n + 1 + h = n + 1
      rw [Nat.add_right_comm, cnt_ge h n hn]

/-- **The number of cross pairs is h (n - h).** -/
theorem cross_count (n h : Nat) (hh : h ≤ n) :
    gsum (fun x => gsum (fun y => ind (cross h x y)) n) n + h * h = h * n := by
  have row : ∀ x, gsum (fun y => ind (cross h x y)) n = gsum (fun y => ind (!Nat.blt y h)) n * ind (Nat.blt x h) := by
    intro x
    show gsum (fun y => ind (Nat.blt x h && !Nat.blt y h)) n = _
    cases Nat.blt x h
    · show gsum (fun y => ind (false && !Nat.blt y h)) n = _ * 0
      rw [Nat.mul_zero]; exact LibAccAssign.sum_zero _ n (fun _ _ => rfl)
    · show gsum (fun y => ind (true && !Nat.blt y h)) n = _ * 1
      rw [Nat.mul_one]; rfl
  rw [gsum_congr _ _ n (fun x _ => row x), gsum_mul]
  have hx : gsum (fun x => ind (Nat.blt x h)) n = h := by
    have q : gsum (fun x => ind (Nat.blt x h)) n + gsum (fun y => ind (!Nat.blt y h)) n = n := by
      rw [← gsum_add]
      rw [gsum_congr _ (fun _ => 1) n (fun x _ => by cases Nat.blt x h <;> rfl), LibAccHashCnt.gsum_const, Nat.mul_one]
    have c := cnt_ge h n hh
    refine add_rc _ h (gsum (fun y => ind (!Nat.blt y h)) n) ?_
    rw [q, Nat.add_comm h]; exact c.symm
  rw [hx]
  have c := cnt_ge h n hh
  generalize gsum (fun y => ind (!Nat.blt y h)) n = m at c ⊢
  rw [← c]; lib_nat

end LibAccWires2Q

#print axioms LibAccWires2Q.wires2Q
#print axioms LibAccWires2Q.cross
#print axioms LibAccWires2Q.pand_wires
#print axioms LibAccWires2Q.add_rc
#print axioms LibAccWires2Q.cnt_ge
#print axioms LibAccWires2Q.cross_count
