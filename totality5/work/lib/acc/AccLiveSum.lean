/-
  lib/acc/AccLiveSum.lean — T46 shared library, P vs NP cell 5' (round 570). General live-gate pair count: in an XOR of
  MOD_3 gates (0/1 weights) computing b2, for every assignment x and every set F of inputs where x is 0,
  |F|^2 <= |F| + sum over the gates g that are not at a switch-off point of x (t_g(c) != t_g(c+2), c = cntS S_g x n)
  of |S_g cap F|^2 (live_sum). Killed gates drop out of the count, live large gates may stay.
    kil, live_cover, live_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFewBig
namespace LibAccLiveSum
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)

/-- Gate g is live at x: its second coefficient does not vanish. -/
def kil (t : T3) (c : Nat) : Bool := xor (ev t c) (ev t (c + 2))

theorem live_cover (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (x F : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hF : ∀ j, F j = true → x j = false)
    (b c : Nat) (hb : b < n) (hc : c < n) (hbc : b ≠ c) (fb : F b = true) (fc : F c = true) :
    ∃ g, g < r ∧ (S g b && kil (t g) (cntS (S g) x n)) = true ∧ (S g c && kil (t g) (cntS (S g) x n)) = true := by
  obtain ⟨g, hg, hA, hL⟩ := LibAccLivePair.live_pair n r S t hC b c hb hc hbc x
  have xb := hF b fb
  have xc := hF c fc
  have hx : ∀ m, LibAccFacetList.memB [b, c] m = true → x m = false := by
    intro m hm
    have hm' : (Nat.beq m b || (Nat.beq m c || false)) = true := hm
    cases a : Nat.beq m b
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [LibAccFacetList.beqT m c hm']; exact xc
    · rw [LibAccFacetList.beqT m b a]; exact xb
  rw [LibAccPairFree.cnt_off_pair (S g) x [b, c] hx n] at hL
  have hA' : (S g b && (S g c && true)) = true := hA
  refine ⟨g, hg, ?_⟩
  show (S g b && xor (ev (t g) (cntS (S g) x n)) (ev (t g) (cntS (S g) x n + 2))) = true ∧
    (S g c && xor (ev (t g) (cntS (S g) x n)) (ev (t g) (cntS (S g) x n + 2))) = true
  rw [hL]
  revert hA'
  cases S g b <;> cases S g c <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

/-- **Live-gate pair count.** -/
theorem live_sum (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (x F : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hF : ∀ j, F j = true → x j = false) :
    gsum (fun b => ind (F b)) n * gsum (fun b => ind (F b)) n ≤ gsum (fun b => ind (F b)) n +
      gsum (fun g => gsum (fun b => ind ((S g b && kil (t g) (cntS (S g) x n)) && F b)) n
        * gsum (fun b => ind ((S g b && kil (t g) (cntS (S g) x n)) && F b)) n) r :=
  LibAccPairFree.pair_countP n r (fun g b => S g b && kil (t g) (cntS (S g) x n)) F
    (fun b c hb hc hbc fb fc => live_cover n r S t x F hC hF b c hb hc hbc fb fc)

end LibAccLiveSum

#print axioms LibAccLiveSum.kil
#print axioms LibAccLiveSum.live_cover
#print axioms LibAccLiveSum.live_sum
