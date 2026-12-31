/-
  lib/acc/AccDomPair.lean — T46 shared library, P vs NP cell 5' (round 747). **Pair counting on a domain.** For an XOR
  of MOD_6 count gates computing the second count bit on a domain A of size a, with every non-affine gate having at
  most m wires into A, a * a <= a + m * W_A where W_A is the number of wires into A (pairs_boundA). Proved by listing A
  (elems), reindexing the gates along the list (nthd, cnt_nth, cnt_dom) and the pair count of AccPairCount2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDomCancel
namespace LibAccDomPair
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le)
open LibAccSubXor (sub)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd cntL cnt_split cntS_eqOn Pm)
open LibAccMod3Gates (sz)
open LibAccSubPeriod (Fm affine)
open LibAccAffPair (elems elems_lt elems_nd elems_in elems_all elems_len)
open LibAccB2Wires43 (nonaff_of ind_and_le)
open LibAccPairCount2 (pair_count2F)
open LibAccDomCancel (DomC pair_twoA)

def nthd : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: L, i + 1 => nthd L i

theorem nthd_mem : ∀ (L : List Nat) (i : Nat), i < L.length → memB L (nthd L i) = true
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: _, 0, _ => by show (Nat.beq x x || _) = true; rw [LibMod.beq_self]; rfl
  | x :: L, i + 1, h => by
    show (Nat.beq (nthd L i) x || memB L (nthd L i)) = true
    rw [nthd_mem L i (Nat.lt_of_succ_lt_succ h), Bool.or_true]

theorem nthd_inj : ∀ (L : List Nat), nd L = true → ∀ i j, i < L.length → j < L.length → nthd L i = nthd L j → i = j
  | [], _, i, _, h, _, _ => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: L, hn, 0, j + 1, _, hj, e => by
    have hn' : (!memB L x && nd L) = true := hn
    have m := nthd_mem L j (Nat.lt_of_succ_lt_succ hj)
    have e' : x = nthd L j := e
    rw [← e'] at m
    rw [m] at hn'; exact Bool.noConfusion hn'
  | x :: L, hn, i + 1, 0, hi, _, e => by
    have hn' : (!memB L x && nd L) = true := hn
    have m := nthd_mem L i (Nat.lt_of_succ_lt_succ hi)
    have e' : nthd L i = x := e
    rw [e'] at m
    rw [m] at hn'; exact Bool.noConfusion hn'
  | x :: L, hn, i + 1, j + 1, hi, hj, e => by
    have hn' : (!memB L x && nd L) = true := hn
    cases a : nd L
    · rw [a, Bool.and_false] at hn'; exact Bool.noConfusion hn'
    · exact congrArg Nat.succ (nthd_inj L a i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) e)

theorem gsum_first (g : Nat → Nat) : ∀ n, gsum g (n + 1) = g 0 + gsum (fun j => g (j + 1)) n
  | 0 => by show 0 + g 0 = g 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show gsum g (n + 1) + g (n + 1) = g 0 + (gsum (fun j => g (j + 1)) n + g (n + 1))
    rw [gsum_first g n, Nat.add_assoc]

theorem cnt_nth (P : Nat → Bool) : ∀ L : List Nat, gsum (fun i => ind (P (nthd L i))) L.length = cntL L P
  | [] => rfl
  | x :: L => by
    show gsum (fun i => ind (P (nthd (x :: L) i))) (L.length + 1) = cond (P x) 1 0 + cntL L P
    rw [gsum_first, ← cnt_nth P L]
    rfl

theorem cntS_ff (y : Nat → Bool) : ∀ n, cntS (fun _ => false) y n = 0
  | 0 => rfl
  | n + 1 => by
    show cntS (fun _ => false) y n + cond (false && y n) 1 0 = 0
    rw [cntS_ff y n]; rfl

/-- The list of A counts any set inside A. -/
theorem cnt_dom (A Q : Nat → Bool) (n : Nat) : cntL (elems A n) Q = cntS A Q n := by
  have s := cnt_split Q n (elems A n) A (elems_nd A n) (fun j hj => ⟨elems_in A n j hj, elems_lt A n j hj⟩)
  have z : cntS (Pm (elems A n) A) Q n = 0 := by
    rw [cntS_eqOn (Pm (elems A n) A) (fun _ => false) Q n (fun j hj => by
      show (A j && !memB (elems A n) j) = false
      cases a : A j
      · rfl
      · rw [elems_all A n j hj a]; rfl), cntS_ff]
  rw [z, Nat.zero_add] at s
  exact s.symm

/-- **Pair counting on a domain.** -/
theorem pairs_boundA (n r m : Nat) (A : Nat → Bool) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : DomC n r A S (fun g => Fm (fm g)))
    (hsz : ∀ g, g < r → affine (fm g) = false → cntS A (S g) n ≤ m) :
    sz A n * sz A n ≤ sz A n + m * gsum (fun g => cntS A (S g) n) r := by
  let E := elems A n
  have hE : E.length = sz A n := elems_len A n
  let T : Nat → Nat → Bool := fun g i => S g (nthd E i) && !affine (fm g)
  have pc := pair_count2F E.length r m T
    (fun b c hb hc hbc => by
      have mb := nthd_mem E b hb
      have mc := nthd_mem E c hc
      obtain ⟨g, hg, h1, h2, h3⟩ := pair_twoA n r A S (fun g => Fm (fm g)) hC (nthd E b) (nthd E c)
        (elems_lt A n _ mb) (elems_lt A n _ mc) (elems_in A n _ mb) (elems_in A n _ mc)
        (fun e => hbc (nthd_inj E (elems_nd A n) b c hb hc e))
      have na : affine (fm g) = false := nonaff_of (fm g) 0 h3
      refine ⟨g, hg, ?_, ?_⟩
      · show (S g (nthd E b) && !affine (fm g)) = true; rw [h1, na]; rfl
      · show (S g (nthd E c) && !affine (fm g)) = true; rw [h2, na]; rfl)
    (fun g hg => by
      cases a : affine (fm g)
      · have e : gsum (fun i => ind (T g i)) E.length = cntS A (S g) n := by
          rw [← cnt_dom A (S g) n, ← cnt_nth (S g) E]
          exact gsum_congr _ _ _ (fun i _ => by
            show ind (S g (nthd E i) && !affine (fm g)) = ind (S g (nthd E i)); rw [a, Bool.not_false, Bool.and_true])
        rw [e]; exact hsz g hg a
      · have e : gsum (fun i => ind (T g i)) E.length = gsum (fun _ => 0) E.length :=
          gsum_congr _ _ _ (fun i _ => by show ind (S g (nthd E i) && !affine (fm g)) = 0; rw [a, Bool.not_true, Bool.and_false]; rfl)
        rw [e, LibAccHashCnt.gsum_const, Nat.mul_zero]; exact Nat.zero_le m)
  have le1 : gsum (fun g => gsum (fun i => ind (T g i)) E.length) r ≤ gsum (fun g => cntS A (S g) n) r :=
    gsum_le _ _ r (fun g _ => by
      rw [← cnt_dom A (S g) n, ← cnt_nth (S g) E]
      exact gsum_le _ _ _ (fun i _ => ind_and_le (S g (nthd E i)) (!affine (fm g))))
  rw [hE] at pc le1
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) pc) (Nat.add_le_add_left (Nat.mul_le_mul_left m le1) _)

end LibAccDomPair

#print axioms LibAccDomPair.nthd
#print axioms LibAccDomPair.nthd_mem
#print axioms LibAccDomPair.nthd_inj
#print axioms LibAccDomPair.gsum_first
#print axioms LibAccDomPair.cnt_nth
#print axioms LibAccDomPair.cntS_ff
#print axioms LibAccDomPair.cnt_dom
#print axioms LibAccDomPair.pairs_boundA
