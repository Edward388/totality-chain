/-
  lib/acc/AccDegDrop.lean — T46 shared library, P vs NP cell 5' (round 629). A family of gates drops out of the
  live-pair count by a degree argument, with no inputs switched on. In an XOR of MOD_3 gates (0/1 weights) computing
  b2, let F = e :: L be distinct inputs (|L| >= 3) such that every gate containing L also contains e. Then at every
  x that is 0 on F, the gates containing F have, together, a constant period-3 table (fam_const): their |F|-th and
  (|F| - 1)-th coefficients vanish (b2 has degree 2, coef_gen), the coefficients are inner products with the binomial
  parity vectors (it_dot), and a non-constant table would meet one of them (AccPar3Cycle.v_hit). Hence their second
  differences XOR to 0 and every pair of F is covered by a live gate not containing F (deg_cover), so
  |F|^2 <= |F| + sum over the gates not containing F of their live F-points squared (deg_sum). Gates switched off
  elsewhere (e.g. by Yu's assignment) stay off.
    trip, it_dot, txor, tz, tsum, dot_txor, xg_dot, allL_eq, nd_tail, sub_b2_len, nc, const_of, fam_const, deg_cover, deg_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFamKill
import lib.acc.AccPar3Cycle
namespace LibAccDegDrop
set_option autoImplicit false
open LibAccDelta3 (T3 it dl)
open LibAccSubXor (ev cntB sub)
open LibAccSubXor2 (rotN ev_shift)
open LibAccSubXorTop (xsF b2f sub_b2)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd allL allL_t Pm)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccLiveSum (kil)
open LibAccFamKill (xg xs_xg xg_congr)
open LibAccPar3Cycle (v dot v_hit)

def trip (T : T3) : Bool × Bool × Bool := (T.a, T.b, T.c)

/-- The k-th coefficient of a period-3 table is its inner product with the binomial parity vector v k. -/
theorem it_dot : ∀ (k : Nat) (T : T3), (it k T).a = dot (trip T) (v k)
  | 0, ⟨a, b, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  | k + 1, ⟨a, b, c⟩ => by
    show (it k (dl ⟨a, b, c⟩)).a = dot (a, b, c) (v (k + 1))
    rw [it_dot k]
    show dot (xor a b, xor b c, xor c a) (v k) =
      dot (a, b, c) (xor (v k).1 (v k).2.2, xor (v k).2.1 (v k).1, xor (v k).2.2 (v k).2.1)
    generalize v k = w
    obtain ⟨w0, w1, w2⟩ := w
    cases a <;> cases b <;> cases c <;> cases w0 <;> cases w1 <;> cases w2 <;> rfl

def txor (A B : Bool × Bool × Bool) : Bool × Bool × Bool := (xor A.1 B.1, xor A.2.1 B.2.1, xor A.2.2 B.2.2)

def tz : Bool × Bool × Bool := (false, false, false)

def tsum (f : Nat → Bool × Bool × Bool) : Nat → Bool × Bool × Bool
  | 0 => tz
  | r + 1 => txor (tsum f r) (f r)

theorem dot_txor (A B w : Bool × Bool × Bool) : dot (txor A B) w = xor (dot A w) (dot B w) := by
  obtain ⟨a0, a1, a2⟩ := A
  obtain ⟨b0, b1, b2⟩ := B
  obtain ⟨w0, w1, w2⟩ := w
  cases w0 <;> cases w1 <;> cases w2 <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl

theorem xg_dot (P : Nat → Bool) (T : Nat → Bool × Bool × Bool) (w : Bool × Bool × Bool) : ∀ r,
    xg (fun g => P g && dot (T g) w) r = dot (tsum (fun g => cond (P g) (T g) tz) r) w
  | 0 => by
    show false = dot tz w
    obtain ⟨w0, w1, w2⟩ := w
    rfl
  | r + 1 => by
    show xor (xg (fun g => P g && dot (T g) w) r) (P r && dot (T r) w)
      = dot (txor (tsum (fun g => cond (P g) (T g) tz) r) (cond (P r) (T r) tz)) w
    rw [dot_txor, xg_dot P T w r]
    cases P r
    · show _ = xor _ (dot tz w)
      obtain ⟨w0, w1, w2⟩ := w
      rfl
    · rfl

theorem allL_eq (P : Nat → Bool) (e : Nat) (L : List Nat) (h : allL P L = true → P e = true) :
    allL P L = allL P (e :: L) := by
  show allL P L = (P e && allL P L)
  cases a : allL P L
  · cases P e <;> rfl
  · rw [h a]; rfl

theorem nd_tail (e : Nat) (L : List Nat) (h : nd (e :: L) = true) : nd L = true := by
  have h' : (!memB L e && nd L) = true := h
  revert h'
  cases memB L e <;> cases nd L <;> intro h' <;> first | rfl | exact Bool.noConfusion h'

theorem sub_b2_len (L : List Nat) (hlen : 3 ≤ L.length) (c : Nat) :
    sub L.length (fun w => b2f (c + w)) = false ∧ sub (L.length + 1) (fun w => b2f (c + w)) = false := by
  obtain ⟨d, hd⟩ := Nat.le.dest hlen
  rw [← hd, Nat.add_comm 3 d]
  exact ⟨sub_b2 c d, sub_b2 c (d + 1)⟩

theorem nc (a b c : Bool) (h : a ≠ b ∨ b ≠ c) : ¬(a = b ∧ b = c) := fun q => h.elim (fun x => x q.1) (fun x => x q.2)

theorem const_of (M : Nat) (hM : 2 ≤ M) (A : Bool × Bool × Bool) (h1 : dot A (v M) = false)
    (h2 : dot A (v (M - 1)) = false) : A.1 = A.2.1 ∧ A.2.1 = A.2.2 := by
  obtain ⟨a, b, c⟩ := A
  have key := fun hA => v_hit (a, b, c) hA M hM
  revert key h1 h2
  cases a <;> cases b <;> cases c <;> intro h1 h2 key <;>
    first
    | exact ⟨rfl, rfl⟩
    | (exfalso
       rcases key (nc _ _ _ (by decide)) with h | h
       · exact Bool.noConfusion (h1.symm.trans h)
       · exact Bool.noConfusion (h2.symm.trans h))

/-- **The gates containing F have a constant joint table, so their second differences cancel.** -/
theorem fam_const (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (e : Nat) (L : List Nat) (hnd : nd (e :: L) = true) (hlt : ∀ j, memB (e :: L) j = true → j < n)
    (hlen : 3 ≤ L.length) (htail : ∀ g, allL (S g) L = true → S g e = true)
    (x : Nat → Bool) (hx : ∀ j, memB (e :: L) j = true → x j = false) :
    xg (fun g => (allL (S g) (e :: L) && true) && kil (t g) (cntS (S g) x n)) r = false := by
  have hxL : ∀ j, memB L j = true → x j = false := fun j hj => hx j (by
    show (Nat.beq j e || memB L j) = true
    rw [hj]; cases Nat.beq j e <;> rfl)
  have hltL : ∀ j, memB L j = true → j < n := fun j hj => hlt j (by
    show (Nat.beq j e || memB L j) = true
    rw [hj]; cases Nat.beq j e <;> rfl)
  have hz := sub_b2_len L hlen
  have c1 := LibAccCoefSystem.coef_gen n r S t (e :: L) hnd hlt hC x
  have c2 := LibAccCoefSystem.coef_gen n r S t L (nd_tail e L hnd) hltL hC x
  have c1' := c1.trans (hz _).2
  have c2' := c2.trans (hz _).1
  -- the family and its joint table
  have E1 : xg (fun g => allL (S g) (e :: L) && dot (trip (rotN (cntS (S g) x n) (t g))) (v (L.length + 1))) r = false := by
    refine Eq.trans (xg_congr _ _ r (fun g _ => ?_)) ((xs_xg _ x r).symm.trans c1')
    show (allL (S g) (e :: L) && dot (trip (rotN (cntS (S g) x n) (t g))) (v (L.length + 1)))
      = cond (allL (S g) (e :: L)) (it (L.length + 1) (rotN (cntS (Pm (e :: L) (S g)) x n) (t g))).a false
    rw [LibAccPairFree.cnt_off_pair (S g) x (e :: L) hx n, it_dot]
    cases allL (S g) (e :: L) <;> rfl
  have E2 : xg (fun g => allL (S g) (e :: L) && dot (trip (rotN (cntS (S g) x n) (t g))) (v L.length)) r = false := by
    refine Eq.trans (xg_congr _ _ r (fun g _ => ?_)) ((xs_xg _ x r).symm.trans c2')
    show (allL (S g) (e :: L) && dot (trip (rotN (cntS (S g) x n) (t g))) (v L.length))
      = cond (allL (S g) L) (it L.length (rotN (cntS (Pm L (S g)) x n) (t g))).a false
    rw [LibAccPairFree.cnt_off_pair (S g) x L hxL n, it_dot, ← allL_eq (S g) e L (htail g)]
    cases allL (S g) L <;> rfl
  rw [xg_dot] at E1 E2
  have hconst := const_of (L.length + 1) (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hlen)) (Nat.le_succ _)) _ E1 E2
  refine Eq.trans (xg_congr _ (fun g => allL (S g) (e :: L) && dot (trip (rotN (cntS (S g) x n) (t g))) (true, false, true)) r
    (fun g _ => ?_)) ?_
  · show ((allL (S g) (e :: L) && true) && xor (ev (t g) (cntS (S g) x n + 0)) (ev (t g) (cntS (S g) x n + 2)))
      = (allL (S g) (e :: L) && dot (trip (rotN (cntS (S g) x n) (t g))) (true, false, true))
    rw [ev_shift, ev_shift]
    generalize rotN (cntS (S g) x n) (t g) = T
    obtain ⟨a, b, c⟩ := T
    cases allL (S g) (e :: L) <;> cases a <;> cases b <;> cases c <;> rfl
  · rw [xg_dot]
    generalize tsum _ r = H at hconst ⊢
    obtain ⟨a, b, c⟩ := H
    obtain ⟨h1, h2⟩ := hconst
    show xor (xor (a && true) (b && false)) (c && true) = false
    have h1' : a = b := h1
    have h2' : b = c := h2
    rw [h1', h2']
    cases c <;> rfl

/-- **Every pair of F is covered by a live gate not containing F.** -/
theorem deg_cover (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (e : Nat) (L : List Nat) (hnd : nd (e :: L) = true) (hlt : ∀ j, memB (e :: L) j = true → j < n)
    (hlen : 3 ≤ L.length) (htail : ∀ g, allL (S g) L = true → S g e = true)
    (x : Nat → Bool) (hx : ∀ j, memB (e :: L) j = true → x j = false)
    (b c : Nat) (hb : b < n) (hc : c < n) (hbc : b ≠ c) (fb : memB (e :: L) b = true) (fc : memB (e :: L) c = true) :
    ∃ g, g < r ∧ ((!allL (S g) (e :: L) && S g b) && kil (t g) (cntS (S g) x n)) = true ∧
      ((!allL (S g) (e :: L) && S g c) && kil (t g) (cntS (S g) x n)) = true :=
  LibAccFamKill.pair_live n r S t hC (fun g => allL (S g) (e :: L)) (fun _ => true) (memB (e :: L))
    (fun g hg b hb => allL_t (S g) (e :: L) hg b hb) x hx
    (fam_const n r S t hC e L hnd hlt hlen htail x hx) b c hb hc hbc fb fc

/-- **Pair count without the gates containing F.** -/
theorem deg_sum (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (e : Nat) (L : List Nat) (hnd : nd (e :: L) = true) (hlt : ∀ j, memB (e :: L) j = true → j < n)
    (hlen : 3 ≤ L.length) (htail : ∀ g, allL (S g) L = true → S g e = true)
    (x : Nat → Bool) (hx : ∀ j, memB (e :: L) j = true → x j = false) :
    gsum (fun b => ind (memB (e :: L) b)) n * gsum (fun b => ind (memB (e :: L) b)) n ≤ gsum (fun b => ind (memB (e :: L) b)) n +
      gsum (fun g => gsum (fun b => ind (((!allL (S g) (e :: L) && S g b) && kil (t g) (cntS (S g) x n)) && memB (e :: L) b)) n
        * gsum (fun b => ind (((!allL (S g) (e :: L) && S g b) && kil (t g) (cntS (S g) x n)) && memB (e :: L) b)) n) r :=
  LibAccPairFree.pair_countP n r (fun g b => (!allL (S g) (e :: L) && S g b) && kil (t g) (cntS (S g) x n)) (memB (e :: L))
    (fun b c hb hc hbc fb fc => deg_cover n r S t hC e L hnd hlt hlen htail x hx b c hb hc hbc fb fc)

end LibAccDegDrop

#print axioms LibAccDegDrop.trip
#print axioms LibAccDegDrop.it_dot
#print axioms LibAccDegDrop.txor
#print axioms LibAccDegDrop.tz
#print axioms LibAccDegDrop.tsum
#print axioms LibAccDegDrop.dot_txor
#print axioms LibAccDegDrop.xg_dot
#print axioms LibAccDegDrop.allL_eq
#print axioms LibAccDegDrop.nd_tail
#print axioms LibAccDegDrop.sub_b2_len
#print axioms LibAccDegDrop.nc
#print axioms LibAccDegDrop.const_of
#print axioms LibAccDegDrop.fam_const
#print axioms LibAccDegDrop.deg_cover
#print axioms LibAccDegDrop.deg_sum
