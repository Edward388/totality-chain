/-
  lib/acc/AccSymNof.lean — T46 shared library, P vs NP cell 5' (round 1562, route E1 step 3). SymLB (AccDepRedU) from
  number-on-forehead hardness. A SYM of ANDs computing the reachability bit on inputs that vanish beyond the 25 n
  edge bits gives, through nof_sim (AccMagNof) applied to the cut input cut (25 n) x, a sum protocol for rch x n 0 0 with
  s + 1 players and numbers at most 2^s, since rch only reads edge bits below 25 n (rch_cut). So
  symlb_of_noprot: ¬ SumProt part s (2^s) (rch · n 0 0) ⇒ SymLB n s, for every partition part.
  Reuses cut, cut_ge (AccConvModel), cut_lt (AccNofInAccD), lenL_eq (AccSatTotal). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRedU
import lib.acc.AccNofFanin
import lib.acc.AccNofInAccD
namespace LibAccSymNof
set_option autoImplicit false
open LibAccW5Reach (orN ed rch orN_congr)
open LibAccMagNof (evT cntT cntJ AllLen nof_sim)
open LibAccNofFanin (SumProt)
open LibAccConvModel (cut cut_ge)
open LibAccNofInAccD (cut_lt)

theorem idx_lt (n l a b : Nat) (hl : l < n) (ha : a < 5) (hb : b < 5) : 25 * l + 5 * a + b < 25 * n := by
  have h1 : 5 * a + b < 25 := LibAccW5Reach.lt25 a b ha hb
  have h2 : 25 * l + 25 ≤ 25 * n := Nat.mul_le_mul_left 25 hl
  have e : 25 * l + 5 * a + b = 25 * l + (5 * a + b) := Nat.add_assoc _ _ _
  rw [e]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) h2

/-- **rch_cut**: reachability on n layers only reads the 25 n edge bits. -/
theorem rch_cut (x : Nat → Bool) (n : Nat) : ∀ m, m ≤ n → ∀ a b, b < 5 → rch (cut (25 * n) x) m a b = rch x m a b
  | 0, _, _, _, _ => rfl
  | m + 1, hm, a, b, hb => by
    show orN (fun c => rch (cut (25 * n) x) m a c && ed (cut (25 * n) x) m c b) 5 = orN (fun c => rch x m a c && ed x m c b) 5
    exact orN_congr _ _ 5 (fun c hc => by
      rw [rch_cut x n m (Nat.le_of_succ_le hm) a c hc]
      show (rch x m a c && cut (25 * n) x (25 * m + 5 * c + b)) = (rch x m a c && x (25 * m + 5 * c + b))
      rw [cut_lt _ x _ (idx_lt n m c b hm hc hb)])

theorem cnt_eq (x : Nat → Bool) : ∀ A : List (List Nat), LibAccPolAnd.cntA x A = cntT x A
  | [] => rfl
  | T :: A => by
    show (match LibAccPolAnd.allT x T with | true => 1 | false => 0) + LibAccPolAnd.cntA x A = cntT x A + cond (evT x T) 1 0
    have e : LibAccPolAnd.allT x T = evT x T := by
      induction T with
      | nil => rfl
      | cons i T ih => show (x i && LibAccPolAnd.allT x T) = (x i && evT x T); rw [ih]
    rw [e, cnt_eq x A, Nat.add_comm]
    cases evT x T <;> rfl

theorem fan_all (s : Nat) : ∀ A : List (List Nat), LibAccShortSize.FanL s A → AllLen s A
  | [], _ => True.intro
  | _ :: A, h => ⟨h.1, fan_all s A h.2⟩

/-- **symlb_of_noprot**: NOF hardness of the reachability bit gives SymLB. -/
theorem symlb_of_noprot (part : Nat → Nat) (n s : Nat)
    (hard : ¬ SumProt part s (2 ^ s) (fun x => rch x n 0 0)) : LibAccDepRedU.SymLB n s :=
  fun A F hfan hlen hev =>
    have hs := nof_sim part s F A (fan_all s A hfan)
    have hlen' : A.length ≤ 2 ^ s := Nat.le_of_lt (LibAccSatTotal.lenL_eq A ▸ hlen)
    hard ⟨fun j x => cntJ part s (cut (25 * n) x) j A, F,
      fun j x x' hx => hs.2.1 j _ _ (fun i hi => by
        show (Nat.blt i (25 * n) && x i) = (Nat.blt i (25 * n) && x' i)
        rw [hx i hi]),
      fun j x => Nat.le_trans (hs.2.2 j _) hlen',
      fun x => by
        show rch x n 0 0 = _
        rw [← rch_cut x n n (Nat.le_refl n) 0 0 (Nat.zero_lt_succ 4),
          hev (cut (25 * n) x) (fun i hi => cut_ge _ x i hi), cnt_eq]
        exact hs.1 _⟩

end LibAccSymNof

#print axioms LibAccSymNof.idx_lt
#print axioms LibAccSymNof.rch_cut
#print axioms LibAccSymNof.cnt_eq
#print axioms LibAccSymNof.fan_all
#print axioms LibAccSymNof.symlb_of_noprot
