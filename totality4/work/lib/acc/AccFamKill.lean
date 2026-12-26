/-
  lib/acc/AccFamKill.lean — T46 shared library, P vs NP cell 5' (round 621). Cancelling a family of gates in the
  live-pair count without switching its gates off one by one. In an XOR of MOD_3 gates (0/1 weights) computing b2,
  let P mark a family of gates and F a set of inputs such that every gate of the family meets F either in all of F or
  in none of it (Q g says which). If four inputs outside F, all 0 at x, lie in every family gate that contains F,
  then switching on 0, 2 or 4 of them gives an assignment y, still 0 on F, at which the family's total second
  difference on F vanishes (orbit parity, AccOrbPar.kil_orb). At that y every pair of F is covered by a live gate
  outside the family (fam_cover), so |F|^2 <= |F| + sum over the gates g outside the family of |S_g cap F|^2 counted
  among live gates (fam_sum): the family drops out of the pair count.
    xg, xs_xg, xg_congr, xg_split, xg_ex, xg_orb, three_zero, cnt_below, cnt_above, cnt_upd, add2, add2_cnt,
    add2_off, pair_live, ne_of_F, fam_cover, fam_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrbPar
namespace LibAccFamKill
set_option autoImplicit false
open LibAccDelta3 (T3 it)
open LibAccSubXor (ev cntB upd bself bne)
open LibAccSubXor2 (rotN)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (Pm allL memB)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccLiveSum (kil)

/-- XOR of f g over g < r. -/
def xg (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | r + 1 => xor (xg f r) (f r)

theorem xs_xg (f : Nat → Bool) (y : Nat → Bool) : ∀ r, xsF (fun g _ => f g) r y = xg f r
  | 0 => rfl
  | r + 1 => by
    show xor (xsF (fun g _ => f g) r y) (f r) = xor (xg f r) (f r)
    rw [xs_xg f y r]

theorem xg_congr (f f' : Nat → Bool) : ∀ r, (∀ g, g < r → f g = f' g) → xg f r = xg f' r
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xg f r) (f r) = xor (xg f' r) (f' r)
    rw [xg_congr f f' r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

theorem xg_split (P f : Nat → Bool) : ∀ r,
    xg f r = xor (xg (fun g => P g && f g) r) (xg (fun g => !P g && f g) r)
  | 0 => rfl
  | r + 1 => by
    show xor (xg f r) (f r) = xor (xor (xg (fun g => P g && f g) r) (P r && f r))
      (xor (xg (fun g => !P g && f g) r) (!P r && f r))
    rw [xg_split P f r]
    cases xg (fun g => P g && f g) r <;> cases xg (fun g => !P g && f g) r <;> cases P r <;> cases f r <;> rfl

theorem xg_ex (f : Nat → Bool) : ∀ r, xg f r = true → ∃ g, g < r ∧ f g = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    cases e : f r
    · have h' : xor (xg f r) (f r) = true := h
      rw [e] at h'
      have h'' : xg f r = true := by
        revert h'; cases xg f r <;> intro h' <;> exact h'
      obtain ⟨g, hg, hf⟩ := xg_ex f r h''
      exact ⟨g, Nat.lt_succ_of_lt hg, hf⟩
    · exact ⟨r, Nat.lt_succ_self r, e⟩

theorem xg_orb (f0 f2 f4 : Nat → Bool) (h : ∀ g, xor (xor (f0 g) (f2 g)) (f4 g) = false) :
    ∀ r, xor (xor (xg f0 r) (xg f2 r)) (xg f4 r) = false
  | 0 => rfl
  | r + 1 => by
    show xor (xor (xor (xg f0 r) (f0 r)) (xor (xg f2 r) (f2 r))) (xor (xg f4 r) (f4 r)) = false
    have i1 := xg_orb f0 f2 f4 h r
    have i2 := h r
    revert i1 i2
    cases xg f0 r <;> cases xg f2 r <;> cases xg f4 r <;> cases f0 r <;> cases f2 r <;> cases f4 r <;>
      intro i1 i2 <;> first | rfl | exact Bool.noConfusion i1 | exact Bool.noConfusion i2

theorem three_zero (a b c : Bool) (h : xor (xor a b) c = false) : a = false ∨ b = false ∨ c = false := by
  revert h
  cases a <;> cases b <;> cases c <;> intro h <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Bool.noConfusion h

theorem cnt_below (P x : Nat → Bool) (u : Nat) : ∀ n, n ≤ u → cntS P (upd x u true) n = cntS P x n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS P (upd x u true) n + cond (P n && cond (Nat.beq n u) true (x n)) 1 0 = cntS P x n + cond (P n && x n) 1 0
    rw [cnt_below P x u n (Nat.le_of_succ_le h), bne n u (Nat.ne_of_lt h)]
    rfl

theorem cnt_above (P x : Nat → Bool) (u : Nat) (hx : x u = false) :
    ∀ d, cntS P (upd x u true) (u + 1 + d) = cntS P x (u + 1 + d) + cond (P u) 1 0
  | 0 => by
    show cntS P (upd x u true) u + cond (P u && cond (Nat.beq u u) true (x u)) 1 0
      = cntS P x u + cond (P u && x u) 1 0 + cond (P u) 1 0
    rw [cnt_below P x u u (Nat.le_refl u), bself u, hx]
    cases P u <;> rfl
  | d + 1 => by
    show cntS P (upd x u true) (u + 1 + d) + cond (P (u + 1 + d) && cond (Nat.beq (u + 1 + d) u) true (x (u + 1 + d))) 1 0
      = cntS P x (u + 1 + d) + cond (P (u + 1 + d) && x (u + 1 + d)) 1 0 + cond (P u) 1 0
    have hne : u + 1 + d ≠ u :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_add_right (u + 1) d))
    rw [cnt_above P x u hx d, bne (u + 1 + d) u hne]
    exact Nat.add_right_comm _ _ _

theorem cnt_upd (P x : Nat → Bool) (u n : Nat) (hx : x u = false) (hu : u < n) :
    cntS P (upd x u true) n = cntS P x n + cond (P u) 1 0 := by
  obtain ⟨d, hd⟩ := Nat.le.dest hu
  rw [← hd]
  exact cnt_above P x u hx d

/-- Switch on two inputs u and v. -/
def add2 (x : Nat → Bool) (u v : Nat) : Nat → Bool := upd (upd x u true) v true

theorem add2_cnt (P x : Nat → Bool) (u v n : Nat) (hu : x u = false) (hv : x v = false) (huv : v ≠ u)
    (hun : u < n) (hvn : v < n) (hPu : P u = true) (hPv : P v = true) :
    cntS P (add2 x u v) n = cntS P x n + 2 := by
  have hv' : upd x u true v = false := by
    show cond (Nat.beq v u) true (x v) = false
    rw [bne v u huv]; exact hv
  show cntS P (upd (upd x u true) v true) n = _
  rw [cnt_upd P (upd x u true) v n hv' hvn, cnt_upd P x u n hu hun, hPu, hPv]
  rfl

theorem add2_off (x : Nat → Bool) (u v j : Nat) (hj : x j = false) (hju : j ≠ u) (hjv : j ≠ v) :
    add2 x u v j = false := by
  show cond (Nat.beq j v) true (cond (Nat.beq j u) true (x j)) = false
  rw [bne j v hjv, bne j u hju]
  exact hj

/-- At an assignment where the family's second difference on F vanishes, every pair of F is covered by a live
gate outside the family. -/
theorem pair_live (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (P Q F : Nat → Bool) (hQ : ∀ g, P g = true → ∀ b, F b = true → S g b = Q g)
    (y : Nat → Bool) (hy : ∀ j, F j = true → y j = false)
    (hfam : xg (fun g => (P g && Q g) && kil (t g) (cntS (S g) y n)) r = false)
    (b c : Nat) (hb : b < n) (hc : c < n) (hbc : b ≠ c) (fb : F b = true) (fc : F c = true) :
    ∃ g, g < r ∧ ((!P g && S g b) && kil (t g) (cntS (S g) y n)) = true ∧
      ((!P g && S g c) && kil (t g) (cntS (S g) y n)) = true := by
  have h0 := LibAccCoefSystem.coef_pair n r S t hC b c hb hc hbc y
  have h1 : xg (fun g => cond (allL (S g) [b, c]) (it 2 (rotN (cntS (Pm [b, c] (S g)) y n) (t g))).a false) r = true :=
    (xs_xg _ y r).symm.trans h0
  have hx : ∀ m, memB [b, c] m = true → y m = false := by
    intro m hm
    have hm' : (Nat.beq m b || (Nat.beq m c || false)) = true := hm
    cases a : Nat.beq m b
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [LibAccFacetList.beqT m c hm']; exact hy c fc
    · rw [LibAccFacetList.beqT m b a]; exact hy b fb
  have h2 : xg (fun g => allL (S g) [b, c] && kil (t g) (cntS (S g) y n)) r = true := by
    rw [xg_congr _ (fun g => cond (allL (S g) [b, c]) (it 2 (rotN (cntS (Pm [b, c] (S g)) y n) (t g))).a false) r
      (fun g _ => by
        show (allL (S g) [b, c] && kil (t g) (cntS (S g) y n)) = cond (allL (S g) [b, c]) (it 2 (rotN (cntS (Pm [b, c] (S g)) y n) (t g))).a false
        rw [LibAccPairFree.cnt_off_pair (S g) y [b, c] hx n, LibAccLivePair.it2_rot]
        cases allL (S g) [b, c] <;> rfl)]
    exact h1
  rw [xg_split P _ r] at h2
  have h3 : xg (fun g => P g && (allL (S g) [b, c] && kil (t g) (cntS (S g) y n))) r = false := by
    rw [xg_congr _ (fun g => (P g && Q g) && kil (t g) (cntS (S g) y n)) r (fun g _ => by
      cases hP : P g
      · rfl
      · show (true && ((S g b && (S g c && true)) && kil (t g) (cntS (S g) y n))) = ((true && Q g) && kil (t g) (cntS (S g) y n))
        rw [hQ g hP b fb, hQ g hP c fc]
        cases Q g <;> rfl)]
    exact hfam
  rw [h3] at h2
  have h2' : xg (fun g => !P g && (allL (S g) [b, c] && kil (t g) (cntS (S g) y n))) r = true := by
    revert h2
    cases xg (fun g => !P g && (allL (S g) [b, c] && kil (t g) (cntS (S g) y n))) r <;> intro h <;> exact h
  obtain ⟨g, hg, e⟩ := xg_ex (fun g => !P g && (allL (S g) [b, c] && kil (t g) (cntS (S g) y n))) r h2'
  refine ⟨g, hg, ?_⟩
  have e' : (!P g && ((S g b && (S g c && true)) && kil (t g) (cntS (S g) y n))) = true := e
  revert e'
  generalize kil (t g) (cntS (S g) y n) = k
  cases P g <;> cases S g b <;> cases S g c <;> cases k <;> intro e' <;>
    first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion e'

theorem ne_of_F (F : Nat → Bool) (j u : Nat) (hj : F j = true) (hu : F u = false) : j ≠ u := by
  intro e
  subst e
  exact Bool.noConfusion (hj.symm.trans hu)

/-- **The family drops out of the pair cover.** Switching on 0, 2 or 4 of the inputs u1..u4 gives y, still 0 on F,
at which every pair of F is covered by a live gate outside the family. -/
theorem fam_cover (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (P Q F x : Nat → Bool) (hF : ∀ j, F j = true → x j = false)
    (hQ : ∀ g, P g = true → ∀ b, F b = true → S g b = Q g)
    (u1 u2 u3 u4 : Nat) (hn1 : u1 < n) (hn2 : u2 < n) (hn3 : u3 < n) (hn4 : u4 < n)
    (hx1 : x u1 = false) (hx2 : x u2 = false) (hx3 : x u3 = false) (hx4 : x u4 = false)
    (hF1 : F u1 = false) (hF2 : F u2 = false) (hF3 : F u3 = false) (hF4 : F u4 = false)
    (h21 : u2 ≠ u1) (h31 : u3 ≠ u1) (h32 : u3 ≠ u2) (h41 : u4 ≠ u1) (h42 : u4 ≠ u2) (h43 : u4 ≠ u3)
    (hU : ∀ g, (P g && Q g) = true → S g u1 = true ∧ S g u2 = true ∧ S g u3 = true ∧ S g u4 = true) :
    ∃ y : Nat → Bool, (∀ j, F j = true → y j = false) ∧
      ∀ b c, b < n → c < n → b ≠ c → F b = true → F c = true →
        ∃ g, g < r ∧ ((!P g && S g b) && kil (t g) (cntS (S g) y n)) = true ∧
          ((!P g && S g c) && kil (t g) (cntS (S g) y n)) = true := by
  have hy1F : ∀ j, F j = true → add2 x u1 u2 j = false := fun j hj =>
    add2_off x u1 u2 j (hF j hj) (ne_of_F F j u1 hj hF1) (ne_of_F F j u2 hj hF2)
  have hy2F : ∀ j, F j = true → add2 (add2 x u1 u2) u3 u4 j = false := fun j hj =>
    add2_off _ u3 u4 j (hy1F j hj) (ne_of_F F j u3 hj hF3) (ne_of_F F j u4 hj hF4)
  have hy3 : add2 x u1 u2 u3 = false := add2_off x u1 u2 u3 hx3 h31 h32
  have hy4 : add2 x u1 u2 u4 = false := add2_off x u1 u2 u4 hx4 h41 h42
  have horb := xg_orb (fun g => (P g && Q g) && kil (t g) (cntS (S g) x n))
    (fun g => (P g && Q g) && kil (t g) (cntS (S g) (add2 x u1 u2) n))
    (fun g => (P g && Q g) && kil (t g) (cntS (S g) (add2 (add2 x u1 u2) u3 u4) n)) (fun g => by
      cases hPQ : (P g && Q g)
      · rfl
      · obtain ⟨s1, s2, s3, s4⟩ := hU g hPQ
        show xor (xor (kil (t g) (cntS (S g) x n)) (kil (t g) (cntS (S g) (add2 x u1 u2) n)))
          (kil (t g) (cntS (S g) (add2 (add2 x u1 u2) u3 u4) n)) = false
        rw [add2_cnt (S g) (add2 x u1 u2) u3 u4 n hy3 hy4 h43 hn3 hn4 s3 s4,
          add2_cnt (S g) x u1 u2 n hx1 hx2 h21 hn1 hn2 s1 s2]
        exact LibAccOrbPar.kil_orb (t g) (cntS (S g) x n)) r
  rcases three_zero _ _ _ horb with h0 | h2 | h4
  · exact ⟨x, hF, fun b c hb hc hbc fb fc => pair_live n r S t hC P Q F hQ x hF h0 b c hb hc hbc fb fc⟩
  · exact ⟨add2 x u1 u2, hy1F, fun b c hb hc hbc fb fc => pair_live n r S t hC P Q F hQ _ hy1F h2 b c hb hc hbc fb fc⟩
  · exact ⟨_, hy2F, fun b c hb hc hbc fb fc => pair_live n r S t hC P Q F hQ _ hy2F h4 b c hb hc hbc fb fc⟩

/-- **Pair count without the family.** -/
theorem fam_sum (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (P Q F x : Nat → Bool) (hF : ∀ j, F j = true → x j = false)
    (hQ : ∀ g, P g = true → ∀ b, F b = true → S g b = Q g)
    (u1 u2 u3 u4 : Nat) (hn1 : u1 < n) (hn2 : u2 < n) (hn3 : u3 < n) (hn4 : u4 < n)
    (hx1 : x u1 = false) (hx2 : x u2 = false) (hx3 : x u3 = false) (hx4 : x u4 = false)
    (hF1 : F u1 = false) (hF2 : F u2 = false) (hF3 : F u3 = false) (hF4 : F u4 = false)
    (h21 : u2 ≠ u1) (h31 : u3 ≠ u1) (h32 : u3 ≠ u2) (h41 : u4 ≠ u1) (h42 : u4 ≠ u2) (h43 : u4 ≠ u3)
    (hU : ∀ g, (P g && Q g) = true → S g u1 = true ∧ S g u2 = true ∧ S g u3 = true ∧ S g u4 = true) :
    ∃ y : Nat → Bool, gsum (fun b => ind (F b)) n * gsum (fun b => ind (F b)) n ≤ gsum (fun b => ind (F b)) n +
      gsum (fun g => gsum (fun b => ind (((!P g && S g b) && kil (t g) (cntS (S g) y n)) && F b)) n
        * gsum (fun b => ind (((!P g && S g b) && kil (t g) (cntS (S g) y n)) && F b)) n) r := by
  obtain ⟨y, _, hc⟩ := fam_cover n r S t hC P Q F x hF hQ u1 u2 u3 u4 hn1 hn2 hn3 hn4 hx1 hx2 hx3 hx4
    hF1 hF2 hF3 hF4 h21 h31 h32 h41 h42 h43 hU
  exact ⟨y, LibAccPairFree.pair_countP n r (fun g b => (!P g && S g b) && kil (t g) (cntS (S g) y n)) F hc⟩

end LibAccFamKill

#print axioms LibAccFamKill.xg
#print axioms LibAccFamKill.xs_xg
#print axioms LibAccFamKill.xg_congr
#print axioms LibAccFamKill.xg_split
#print axioms LibAccFamKill.xg_ex
#print axioms LibAccFamKill.xg_orb
#print axioms LibAccFamKill.three_zero
#print axioms LibAccFamKill.cnt_below
#print axioms LibAccFamKill.cnt_above
#print axioms LibAccFamKill.cnt_upd
#print axioms LibAccFamKill.add2
#print axioms LibAccFamKill.add2_cnt
#print axioms LibAccFamKill.add2_off
#print axioms LibAccFamKill.pair_live
#print axioms LibAccFamKill.ne_of_F
#print axioms LibAccFamKill.fam_cover
#print axioms LibAccFamKill.fam_sum
